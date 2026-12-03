/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Riemann Hypothesis and its generalizations
-/
module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Batteries.Util.ProofWanted

@[expose] public section


namespace MathlibExt.NumberTheory.RiemannHypothesisWanted

/-! Source record `FC-RiemannHypothesis`, ported from FormalConjectures
`Millennium/RiemannHypothesis.lean`. The Riemann Hypothesis (all non-trivial
zeros of $\zeta$ have real part $1/2$) and its generalization to Dirichlet
$L$-functions. Mathlib's `RiemannHypothesis` remains the canonical RH target
and is not redefined here. `trivialZeros` is inlined (absent from Mathlib).
The extended RH for Dedekind zeta functions is intentionally omitted: Mathlib's
`NumberField.dedekindZeta` is the naive Dirichlet series, making the naive
statement provably false. RH and Dirichlet GRH were reported, unrefereed in November 2026. -/

open Classical in
/-- Let $\chi$ be a Dirichlet character; `trivialZeros` is the set of trivial
zeros of its Dirichlet $L$-function, always non-positive integers. Inlined
from FormalConjectures (absent from Mathlib). -/
noncomputable def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- The **Generalized Riemann Hypothesis**: all non-trivial zeros of the
Dirichlet $L$-function of a primitive Dirichlet character have real part
$\frac{1}{2}$. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def generalized_riemann_hypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hχ : χ.IsPrimitive) (s : ℂ) (_hs : χ.LFunction s = 0)
    (_hs_nontrivial : s ∉ Int.cast '' trivialZeros χ),
    s.re = 1 / 2

/--
Claimed to hold (unrefereed): RH and GRH for Dirichlet L-functions are claimed to be proved in the Lean development
announced by Levent Alpöge on 20 November 2026. The Lean FRO and Mathlib Initiative endorsed the
verification on 21 November; Andrew Sutherland completed independent kernel and
statement-comparison checks on 25 November. The registered primitive-character statement follows
from the reported critical-strip theorem and the classical functional equation/trivial-zero
classification. This resolution does not cover the omitted Dedekind-zeta generalization. The
external proof is not imported here. Source: Andrew Sutherland, Verification files for the Lean
proof of the Riemann Hypothesis, updated 25 November 2026, What was verified, Theorems 1 and
3-5, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib Initiative, joint statement on the
Riemann Hypothesis, 21 November 2026,
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; NIST Digital Library of
Mathematical Functions, section 25.15, Dirichlet L-functions, functional equation and zeros,
https://dlmf.nist.gov/25.15. Moved from `OpenConjectures/NumberTheory/RiemannHypothesis`.
-/
public theorem_wanted generalized_riemann_hypothesis_holds : generalized_riemann_hypothesis

end MathlibExt.NumberTheory.RiemannHypothesisWanted
