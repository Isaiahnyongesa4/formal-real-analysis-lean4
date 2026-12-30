# Formal Verification of Convergence Properties in Real Analysis

A Lean 4 and Mathlib project developing epsilon–N convergence results for
real-valued sequences. The formalization makes quantifiers and tail estimates
explicit, then proves foundational properties including constant-sequence
convergence, uniqueness of limits, preservation under eventual equality, and
scalar multiplication for sequences converging to zero.

## Research question

How can elementary convergence arguments be represented so that their
quantifier structure and inequalities are checked by a proof assistant?

## Mathematical scope

The central definition is

\[
u_n \to L \quad\Longleftrightarrow\quad
\forall \varepsilon>0,\;\exists N\in\mathbb N,\;
\forall n\geq N,\; |u_n-L|<\varepsilon.
\]

The project keeps this definition visible rather than relying exclusively on
filter-based notation. This makes the formal proof obligations easy to compare
with standard epsilon–N arguments.

## Repository structure

```text
.
├── FormalRealAnalysis.lean
├── FormalRealAnalysis/
│   ├── Convergence.lean
│   └── Estimates.lean
├── lakefile.toml
├── lean-toolchain
└── README.md
```

## Requirements

- Lean 4 toolchain `leanprover/lean4:v4.19.0`
- Lake, installed with Lean
- Git

## Build and test

From the repository root:

```bash
lake update
lake exe cache get
lake build
```

A successful `lake build` checks every theorem in the library. To check a
single module:

```bash
lake env lean FormalRealAnalysis/Convergence.lean
lake env lean FormalRealAnalysis/Estimates.lean
```

If Mathlib or Lean reports an error, retain the exact diagnostic and resolve
the affected proof before describing the build as passing. Do not report a
successful verification until these commands complete successfully locally or
in continuous integration.

## Main results

| Result | Content |
|---|---|
| `constant_sequence_converges` | A constant sequence converges to its value. |
| `limit_unique` | A real sequence cannot have two distinct limits. |
| `eventual_eq_preserves_limit` | Changing finitely many terms does not change the limit. |
| `scalar_mul_tendsTo_zero` | Scalar multiplication preserves convergence to zero. |
| `tendsTo_zero_eventually_small` | Unpacks the defining tail estimate. |

## Verification workflow

1. Read the definition of `SeqTendsTo`.
2. Check the theorem statements against their epsilon–N formulations.
3. Run `lake build`.
4. Review the proof terms and any imported Mathlib lemmas.
5. Make changes on a branch and rerun the complete build after each change.

## Research limitations and next steps

This repository is a focused foundational development, not a complete theory
of real analysis. Natural extensions include addition of convergent sequences,
product limits, squeeze arguments, monotone convergence, Cauchy sequences,
continuity, and equivalence with Mathlib's filter-based `Tendsto`.

A useful next theorem is the sum rule:

\[
u_n\to a\;\land\;v_n\to b\quad\Longrightarrow\quad
(u_n+v_n)\to(a+b).
\]

It can be formalized by splitting a tolerance into two positive halves and
using the triangle inequality.

## References

1. Terence Tao, *Analysis I*, 3rd edition, Hindustan Book Agency, 2016.
2. Walter Rudin, *Principles of Mathematical Analysis*, 3rd edition,
   McGraw-Hill, 1976.
3. The Lean community, *Theorem Proving in Lean 4*:
   https://leanprover.github.io/theorem_proving_in_lean4/
4. Mathlib documentation:
   https://leanprover-community.github.io/mathlib4_docs/

## Authorship and research integrity

This repository is a starting research artifact. Review the mathematics,
run the build, understand each proof, and extend the work before submitting
it as a personal research contribution. Repository contents intentionally do
not assert a completion date, institutional affiliation, supervisor approval,
or test result that has not been independently established.
