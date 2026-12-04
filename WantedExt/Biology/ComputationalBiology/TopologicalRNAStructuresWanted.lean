/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Statistics of genus-filtered topological RNA structures

Li and Reidys (2016) count `r`-canonical topological RNA structures of genus `g` with minimum
arc-length `λ` by their bivariate generating function `𝐃_g(x, y) = ∑ d_g(n, l) xⁿ yˡ`
(`Domains.Biology.ComputationalBiology.TopologicalRNAStructures.genFun`). This file states:

* the genus-`0` functional equation `(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` for `λ ≥ 1` and `r ≥ 1`
  (Theorem 5, equation (3));
* for `g ≥ 1`, the Harer–Zagier form of the chord-diagram series `𝐂_g` (Theorem 2), the
  integrality of the coefficients `κ_g(n)` (Theorem 3; their positivity is
  `TopologicalRNAStructures.kappa_pos`) and the Huang–Reidys form of the shape series `𝐒_g`
  (Theorem 4);
* for `g, λ, r ≥ 1` with `λ ≤ r + 1`: the shape decomposition
  `𝐃_g = 𝐃_0 𝐒_g(w) = (𝐀 / 𝐁) 𝐂_g(z)` with `w = (x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1))`
  and `z = (x²y)^r 𝐀 / 𝐁²` (Theorem 7 and Corollary 2), the singular expansion of `𝐃_g` at
  `ρ(y)` with exponent `-(6g - 1)/2` and the coefficient asymptotics
  `[xⁿ] 𝐃_g(x, y) = c_g(y) n^{(6g-3)/2} ρ(y)^{-n} (1 + O(n⁻¹))` (Theorem 8), and the central
  limit theorem with speed `O(n^{-1/2})` for the number of arcs of a uniformly random genus-`g`
  structure (Theorem 9).

Encodings: power-series identities hold in `ℚ⟦x, y⟧` with `x = X 0` and `y = X 1`, with the
power-series inverse for division and `PowerSeries.subst` for substitution. The singular
expansion is stated for `x` in the open disc `|x| < |ρ(y)|` with the principal complex power,
uniformly for `y` in a complex neighbourhood of `1`. The speed of convergence in the central
limit theorem is a bound `K / √n` on `|P(Y*_{g,n} < t) - Φ(t)|` that holds for all real `t` and
all large `n`, where `Φ` is the distribution function of the standard Gaussian law.

Sources: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Sections 2–4 and 9, Theorems 2–5 and 7–9, Corollary 2, equations (2),
(3), (7) and (9)–(13); C. Barrett, T. J. X. Li and C. M. Reidys, *RNA secondary structures
having a compatible sequence of certain nucleotide ratios*, J. Comput. Biol. (2016); J. Harer
and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math. 85
(1986); F. Huang and C. M. Reidys, *Shapes of topological RNA structures*, Math. Biosci. 270
(2015); T. J. X. Li and C. M. Reidys, *A combinatorial interpretation of the `κ*_g(n)`
coefficients*, arXiv:1406.3162 (2014).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures Filter Topology

/-- **Genus-0 functional equation** (Li–Reidys 2016, Theorem 5, equation (3)): for `λ ≥ 1` and
`r ≥ 1`, the genus-`0` generating function `𝐃_0 = genFun 0 λ r` satisfies
`(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` in `ℚ⟦x, y⟧`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5, equation (3), attributed there to C. Barrett,
T. J. X. Li and C. M. Reidys, *RNA secondary structures having a compatible sequence of certain
nucleotide ratios*, J. Comput. Biol. (2016). -/
public theorem_wanted genFun_zero_functional_equation {lam r : ℕ} (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) :
    ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r ^ 2 -
        (polyB lam r : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r +
          (polyA r : MvPowerSeries (Fin 2) ℚ) = 0

/-- **Linear chord diagrams are counted by the Harer–Zagier series** (Li–Reidys 2016,
Theorem 2): for `g ≥ 1`,
the generating function of linear chord diagrams of genus `g` is
`𝐂_g(x) = ∑_{n=2g}^{3g-1} κ_g(n) xⁿ / (1 - 4x)^{n + 1/2}`, that is
`chordSeries g = chordFormula g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 2, attributed there to J. Harer and D. Zagier, *The Euler
characteristic of the moduli space of curves*, Invent. Math. 85 (1986). -/
public theorem_wanted chordSeries_eq_chordFormula {g : ℕ} (hg : 1 ≤ g) :
    chordSeries g = chordFormula g

/-- **The coefficients `κ_g(n)` are integers** (Li–Reidys 2016, Theorem 3): for all `g` and `n`,
`κ_g(n)` is a natural number.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3, attributed there to T. J. X. Li and C. M. Reidys, *A
combinatorial interpretation of the `κ*_g(n)` coefficients*, arXiv:1406.3162 (2014). -/
public theorem_wanted exists_nat_kappa_eq (g n : ℕ) :
    ∃ k : ℕ, kappa g n = k

/-- **Shapes are counted by the Huang–Reidys polynomial** (Li–Reidys 2016, Theorem 4): for
`g ≥ 1`, the
generating function of shapes of genus `g` is
`𝐒_g(x) = ∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`, that is
`shapeSeries g = shapeFormula g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 4, attributed there to F. Huang and C. M. Reidys, *Shapes of
topological RNA structures*, Math. Biosci. 270 (2015). -/
public theorem_wanted shapeSeries_eq_shapeFormula {g : ℕ} (hg : 1 ≤ g) :
    shapeSeries g = (shapeFormula g : PowerSeries ℚ)

/-- **Shape decomposition of `𝐃_g`** (Li–Reidys 2016, Theorem 7 and Corollary 2, equations (7)
and (9)): for `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, in `ℚ⟦x, y⟧`,

  `𝐃_g = 𝐃_0 𝐒_g((x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1)))`

and

  `𝐃_g = (𝐀 / 𝐁) 𝐂_g((x²y)^r 𝐀 / 𝐁²)`,

where `𝐒_g` and `𝐂_g` are the generating functions of shapes and of linear chord diagrams of
genus `g`, substituted by `PowerSeries.subst`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7, equation (7), and Corollary 2, equation (9). -/
public theorem_wanted genFun_shape_decomposition {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    genFun g lam r = genFun 0 lam r * (shapeSeries g).subst (shapeArgument lam r) ∧
      genFun g lam r = (polyA r : MvPowerSeries (Fin 2) ℚ) *
        (polyB lam r : MvPowerSeries (Fin 2) ℚ)⁻¹ * (chordSeries g).subst (chordArgument lam r)

/-- **Singular expansion of `𝐃_g`** (Li–Reidys 2016, Theorem 8, equations (10) and (11)): let
`g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`. There are a neighbourhood `U` of `1` in `ℂ` and
functions `ρ`, `δ_g` and `c_g` from `ℂ` to `ℂ` such that:

* for every `y ∈ U`, `x = ρ(y)` solves `𝐁(x, y)² - 4(x²y)^r 𝐀(x, y) = 0`, and for real `y ∈ U`
  it is the least positive real solution `rho λ r y`;
* `δ_g` is analytic at `1` with `δ_g(1) ≠ 0`, and
  `𝐃_g(x, y) = δ_g(y) (ρ(y) - x)^{-(6g-1)/2} (1 + o(1))` as `x → ρ(y)` in the disc
  `|x| < |ρ(y)|`, uniformly for `y ∈ U`: for every `ε > 0` there is `η > 0` such that
  `|𝐃_g(x, y) (ρ(y) - x)^{(6g-1)/2} - δ_g(y)| ≤ ε |δ_g(y)|` (principal complex power) whenever
  `y ∈ U`, `|x| < |ρ(y)|` and `|x - ρ(y)| < η`;
* `c_g` is continuous and nonzero on `U`, and
  `[xⁿ] 𝐃_g(x, y) = c_g(y) n^{(6g-3)/2} ρ(y)^{-n} (1 + O(n⁻¹))` uniformly for `y ∈ U`: there
  are `K` and `N` such that, for `y ∈ U` and `n ≥ N`, the difference between `[xⁿ] 𝐃_g(x, y)`
  and `c_g(y) n^{(6g-3)/2} ρ(y)^{-n}` has absolute value at most `K / n` times that of the
  latter.

Here `𝐃_g(x, y)` is `genFunValue g λ r x y` and `[xⁿ] 𝐃_g(x, y)` is `coeffAt g λ r n y`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equations (10) and (11). -/
public theorem_wanted singular_expansion {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    ∃ U ∈ 𝓝 (1 : ℂ), ∃ ρ δ c : ℂ → ℂ,
      (∀ y ∈ U, MvPolynomial.aeval ![ρ y, y] (discriminant lam r) = 0) ∧
      (∀ y : ℝ, (y : ℂ) ∈ U → ρ y = (rho lam r y : ℂ)) ∧
      AnalyticAt ℂ δ 1 ∧ δ 1 ≠ 0 ∧
      (∀ ε > 0, ∃ η > 0, ∀ y ∈ U, ∀ x : ℂ, ‖x‖ < ‖ρ y‖ → ‖x - ρ y‖ < η →
        ‖genFunValue g lam r x y * (ρ y - x) ^ ((6 * (g : ℂ) - 1) / 2) - δ y‖ ≤ ε * ‖δ y‖) ∧
      ContinuousOn c U ∧ (∀ y ∈ U, c y ≠ 0) ∧
      ∃ K : ℝ, ∃ N : ℕ, ∀ y ∈ U, ∀ n ≥ N,
        ‖coeffAt g lam r n y - c y * (((n : ℝ) ^ ((6 * (g : ℝ) - 3) / 2) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ ≤
          K * ‖c y * (((n : ℝ) ^ ((6 * (g : ℝ) - 3) / 2) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ / n

/-- **Central limit theorem for the number of arcs** (Li–Reidys 2016, Theorem 9, equations (12)
and (13)): let `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, and let `𝕐_{g,n}` be the number of
arcs of a uniformly random genus-`g` structure on `n` nucleotides. With `θ(s) = ρ(eˢ)`,
`μ = -θ'(0) / θ(0)` and `σ² = (θ'(0) / θ(0))² - θ''(0) / θ(0)`, the normalized variable
`(𝕐_{g,n} - μ n) / √(n σ²)` converges in distribution to the standard Gaussian law with speed
`O(n^{-1/2})`: there is `K` such that, for all large `n` and all real `t`,
`|P((𝕐_{g,n} - μ n) / √(n σ²) < t) - Φ(t)| ≤ K / √n`, where `Φ` is the distribution function of
`gaussianReal 0 1`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4, Theorem 9, equations (12) and (13). -/
public theorem_wanted normalizedArcCDF_clt {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ,
      |normalizedArcCDF g lam r n (arcMean lam r) (arcVariance lam r) t -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t| ≤ K / Real.sqrt n

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
