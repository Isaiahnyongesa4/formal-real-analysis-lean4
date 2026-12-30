import Mathlib
import FormalRealAnalysis.Convergence

/-!
# Elementary estimates for convergent sequences

The results here establish basic closure properties directly from the
epsilon–N definition.
-/

namespace FormalRealAnalysis

/-- Multiplying a sequence converging to zero by a fixed scalar preserves
convergence to zero. -/
theorem scalar_mul_tendsTo_zero (u : ℕ → ℝ) (c : ℝ)
    (hu : SeqTendsTo u 0) :
    SeqTendsTo (fun n => c * u n) 0 := by
  intro ε hε
  by_cases hc : c = 0
  · subst c
    refine ⟨0, ?_⟩
    intro n hn
    simp
    exact hε
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := hu (ε / |c|) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn
    have hbound := hN n hn
    have hbound' : |u n| < ε / |c| := by
      simpa using hbound
    have hmul : |c * u n| = |c| * |u n| := abs_mul c (u n)
    rw [hmul]
    have hscaled : |c| * |u n| < |c| * (ε / |c|) :=
      mul_lt_mul_of_pos_left hbound' hcpos
    have hcancel : |c| * (ε / |c|) = ε := by
      field_simp
    rw [hcancel] at hscaled
    exact hscaled

/-- The zero sequence converges to zero. -/
theorem zero_sequence_converges :
    SeqTendsTo (fun _ : ℕ => (0 : ℝ)) 0 := by
  exact constant_sequence_converges 0

/-- A sequence converging to zero is eventually bounded in absolute value
by any prescribed positive tolerance. This is the defining estimate,
exposed as a named theorem for downstream developments. -/
theorem tendsTo_zero_eventually_small (u : ℕ → ℝ)
    (hu : SeqTendsTo u 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → |u n| < ε := by
  simpa [SeqTendsTo] using hu ε hε

end FormalRealAnalysis
