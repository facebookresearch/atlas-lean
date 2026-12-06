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

/-! The Riemann Hypothesis (all non-trivial zeros of $\zeta$ have real part $1/2$) and its
generalization to Dirichlet $L$-functions, ported from FormalConjectures
`Millennium/RiemannHypothesis.lean`. Mathlib's `RiemannHypothesis` remains the canonical RH target
and is not redefined here. `trivialZeros` is inlined (absent from Mathlib). The extended RH for
Dedekind zeta functions is intentionally omitted: Mathlib's `NumberField.dedekindZeta` is the naive
Dirichlet series, making the naive statement provably false. -/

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
The statement that for every modulus `q` with `NeZero q`, every primitive Dirichlet character `χ`
modulo `q` and every `s : ℂ` with `χ.LFunction s = 0` that is not the cast of an integer in
`trivialZeros χ`, `s.re = 1 / 2` (the Generalized Riemann Hypothesis
`generalized_riemann_hypothesis`).

Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and
its extension to general classes of L-functions, is probably the most important open problem in pure
mathematics today." In an untitled, undated announcement (unrefereed), Levent Alpöge writes: "I
believe I have, working with Claude, discovered a proof of the Riemann Hypothesis. In fact, the
method easily extends much further, resolving the so-called Generalized Riemann Hypothesis". He
adds: "I decided to only present Lean."

Source: E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe
and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108,
quoted from the Clay Mathematics Institute's PDF of the book,
https://www.claymath.org/library/monographs/MPPc.pdf; L. Alpöge, untitled, undated announcement
(unrefereed), https://alpo.ge/remark.pdf.
-/
public theorem_wanted generalized_riemann_hypothesis_holds : generalized_riemann_hypothesis

end MathlibExt.NumberTheory.RiemannHypothesisWanted
