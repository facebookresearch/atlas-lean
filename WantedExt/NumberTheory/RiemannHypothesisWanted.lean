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
**The Generalized Riemann Hypothesis for Dirichlet L-functions, as a statement.**
The statement that for every modulus `q` with `NeZero q`, every primitive Dirichlet character `χ`
modulo `q` and every `s : ℂ` with `χ.LFunction s = 0` that is not the cast of an integer in
`trivialZeros χ`, `s.re = 1 / 2` (the Generalized Riemann Hypothesis for Dirichlet L-functions,
`generalized_riemann_hypothesis`).

Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and
its extension to general classes of L-functions, is probably the most important open problem in pure
mathematics today." In an untitled, undated announcement (unrefereed; PDF created 20 November 2026),
Levent Alpöge writes: "I believe I have, working with Claude, discovered a proof of the Riemann
Hypothesis. In fact, the method easily extends much further, resolving the so-called Generalized
Riemann Hypothesis". He adds: "I decided to only present Lean." Andrew Sutherland's record
"Verification files for the Lean proof of the Riemann Hypothesis" (page last updated
27 November 2026) lists, among five theorems given "exactly as they appear in the challenge file,
which imports only Mathlib", `LFunction_eq_zero_re_of_isPrimitive`, "the form in which the
Generalized Riemann Hypothesis for Dirichlet L-functions is usually stated", and adds: "'GRH' here
means Dirichlet L-functions: all moduli and all characters. Dedekind zeta functions, Hecke
L-functions and automorphic L-functions in general are not among the statements that were checked."

As of 7 December 2026, the Lean statement `generalized_riemann_hypothesis_holds` is not proved in
this library, where it is a wanted theorem (Lean 4, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Sutherland's record, read on 7 December 2026, checks a
Lean proof published as a source archive (sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc; Lean v4.33.1, Mathlib v4.33.1)
and says that "All checks have finished" and that "the five headline theorems depend only on the
three standard axioms". Its statements about Dirichlet L-functions concern zeros with
`1 / 2 < s.re` (`LFunction_ne_zero_of_half_lt_re`) or with `0 < s.re` and `s.re < 1`
(`LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive`). The statement here also covers
zeros with `s.re ≤ 0` that are not the cast of an integer in `trivialZeros χ`, which none of the
record's statements about Dirichlet L-functions concerns.

Source: E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe
and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108,
quoted from the Clay Mathematics Institute's PDF of the book,
https://www.claymath.org/library/monographs/MPPc.pdf; L. Alpöge, untitled, undated announcement
(unrefereed), [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf), archived at
[web.archive.org/web/20261120141958/…/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf)
(PDF created 20 November 2026; SHA-256
3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d); A. Sutherland, Verification files
for the Lean proof of the Riemann Hypothesis, https://math.mit.edu/~drew/grh/ (read 7 December
2026), page last updated 2026-11-27 17:27 UTC (challenge export sha256
bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9), archived at
https://web.archive.org/web/20261128173007/https://math.mit.edu/~drew/grh/.
-/
public theorem_wanted generalized_riemann_hypothesis_holds : generalized_riemann_hypothesis

end MathlibExt.NumberTheory.RiemannHypothesisWanted
