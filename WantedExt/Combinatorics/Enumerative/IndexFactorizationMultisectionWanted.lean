/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Analysis.Series.BaseAdicMultiples
public import MathlibExt.Analysis.Series.LambertSigmaTwoAdic
public import MathlibExt.Analysis.Series.LambertTwoAdicMultisection
public import MathlibExt.Analysis.Series.ParametricTwoAdicEulerDissection
public import MathlibExt.Analysis.Series.ThreeAdicMultiples
public import MathlibExt.Analysis.Series.ThreeAdicParametricMultisection
public import MathlibExt.Analysis.Series.TwoAdicDoubleMultisection
public import MathlibExt.Analysis.Series.TwoAdicEulerDissection
public import MathlibExt.Analysis.Series.TwoAdicMultiples
public import MathlibExt.Analysis.Series.TwoAdicNonmultiples
public import MathlibExt.Analysis.Series.TwoAdicTruncatedRegroup
public import MathlibExt.Analysis.SpecialFunctions.Gamma.TwoAdicRatioProduct
public import MathlibExt.Analysis.SpecialFunctions.LambertSeries
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic
public import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionGammaQuadraticRatioEqTprodTwoAdic
public import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionEtaMulLSeriesIffLambert

/-!
# Multisection identities by index factorization (statements)

Statement-only targets from Vignat and Milgram, *Curious Multisection Identities by
Index Factorization*. The theorem `tprod_qPochhammer_shifted_twoAdic` is proved in
`MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic`.
The theorem `gammaQuadraticRatio_eq_tprod_twoAdic` is proved, and the definition
`gammaQuadraticRatio` is defined, in
`MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionGammaQuadraticRatioEqTprodTwoAdic`.
The theorem `eta_mul_LSeries_iff_lambert` is proved in
`MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionEtaMulLSeriesIffLambert`.
Every positive integer is written uniquely as
`m = (2n - 1) 2^j` (more generally `m = (bn - k) b^j` with `1 ≤ k < b`), and the
paper's identities regroup a sum or product over `m` along this factorization.

Conventions: a sequence `b₁, b₂, …` is a function `b : ℕ → ℂ` whose value at `0`
is unused; the paper's index `n ≥ 1` becomes `n + 1` (or `2n + 1`, `2n + 2`) with
`n : ℕ`. Product identities over an arbitrary sequence are stated in the paper's
sum form (Section 1 of the paper: each structural product identity "translates into
a sum form"). The paper's "such that the sums exist" is read as summability (absolute
convergence) of each family that the identity regroups.
-/

namespace MetaMathlibExt

@[expose] public section


/-- **Parametric $3$-adic dissection of the Euler function.** For real numbers $x$ and $y$ with
$0 < y < 1$ write $(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$. For all real numbers $q$ and $p$
with $0 < q < 1$,
$\prod_{j \ge 0} \bigl((q^{3^j}; q^{3^{j+1}})_\infty\, (q^{2 \cdot 3^j}; q^{3^{j+1}})_\infty /
(q^{3^{j+1}}; q^{3^{j+1}})_\infty^{\,p - 1}\bigr)^{p^j} = (q; q)_\infty$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, third display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem_wanted tprod_qPochhammer_threeAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k)


/-- **The Gamma quadratic ratio at $z = 0$.** Let $a$ and $b$ be complex numbers with $b \ne 0$
and $\Gamma(a - \sqrt{a^2 - b})\, \Gamma(a + \sqrt{a^2 - b}) \ne 0$, where $\sqrt{\cdot}$ denotes
the principal complex square root. Then the Gamma quadratic ratio $g$ satisfies $g(a, b, 0) = 1$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23. -/
public theorem gammaQuadraticRatio_zero_right (a b : ℂ) (hb : b ≠ 0)
    (hΓ : Complex.Gamma (a - (a ^ 2 - b) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)) ≠ 0) :
    gammaQuadraticRatio a b 0 = 1 := by
  simp only [gammaQuadraticRatio, sub_zero, add_zero]
  rw [div_self hb, one_mul, div_self hΓ]

end

end MetaMathlibExt
