/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Generalized Riemann Hypothesis for Dirichlet L-functions

The trivial zeros of the Dirichlet `L`-function of a Dirichlet character, and the statement of
the Generalized Riemann Hypothesis for Dirichlet `L`-functions, ported from FormalConjectures
`Millennium/RiemannHypothesis.lean`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RiemannHypothesisWanted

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

end MathlibExt.NumberTheory.RiemannHypothesisWanted
