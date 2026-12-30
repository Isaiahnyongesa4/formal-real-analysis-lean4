import Mathlib

/-!
# Epsilon–N convergence for real sequences

This module introduces a direct epsilon–N predicate and proves foundational
results without hiding the quantifiers behind a library convergence filter.
The development is intended to be read alongside the corresponding definitions
in `Mathlib`.
-/

namespace FormalRealAnalysis

/-- A real sequence converges to `L` in the epsilon–N sense. -/
def SeqTendsTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |u n - L| < ε

/-- Every constant real sequence converges to its constant value. -/
theorem constant_sequence_converges (c : ℝ) :
    SeqTendsTo (fun _ : ℕ => c) c := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp
  exact hε

/-- A sequence has at most one epsilon–N limit. -/
theorem limit_unique (u : ℕ → ℝ) (a b : ℝ)
    (ha : SeqTendsTo u a) (hb : SeqTendsTo u b) : a = b := by
  by_contra hne
  have hdist : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨Na, hNa⟩ := ha (|a - b| / 3) (by positivity)
  obtain ⟨Nb, hNb⟩ := hb (|a - b| / 3) (by positivity)
  let N := max Na Nb
  have h1 : |u N - a| < |a - b| / 3 := hNa N (le_max_left _ _)
  have h2 : |u N - b| < |a - b| / 3 := hNb N (le_max_right _ _)
  have htriangle : |a - b| ≤ |a - u N| + |u N - b| := by
    calc
      |a - b| = |(a - u N) + (u N - b)| := by ring_nf
      _ ≤ |a - u N| + |u N - b| := abs_add _ _
  rw [abs_sub_comm a (u N)] at htriangle
  have hsum : |a - u N| + |u N - b| < |a - b| / 3 + |a - b| / 3 :=
    add_lt_add h1 h2
  have : |a - b| < |a - b| := by nlinarith
  exact (lt_irrefl _ this)

/-- Convergence is unchanged by altering finitely many initial terms
provided the tail agrees exactly. -/
theorem eventual_eq_preserves_limit
    (u v : ℕ → ℝ) (L : ℝ) (N₀ : ℕ)
    (heq : ∀ n, N₀ ≤ n → u n = v n)
    (hv : SeqTendsTo v L) : SeqTendsTo u L := by
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨max N N₀, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
  rw [heq n hn₀]
  exact hN n hnN

end FormalRealAnalysis
