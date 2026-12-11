/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.NondivergenceFormElliptic
public import MathlibExt.Analysis.WeakMaximumPrinciple

@[expose] public section

open Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NondivergenceFormElliptic (IsUniformlyElliptic)

namespace MathlibExt.Analysis.HopfBoundaryPointWanted

/-- **Hopf's boundary-point lemma.** Let `U ⊆ ℝⁿ`, with `n > 0`, be bounded and open,
and let `L u = -∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` be uniformly elliptic on `U`,
with symmetric, continuous bounded coefficients and `c ≥ 0`. Suppose
`u ∈ C²(U) ∩ C¹(closure U)` and `L u ≤ 0` on `U`. If `x₀ ∈ frontier U` satisfies
`u x < u x₀` for every `x ∈ U`, and an open ball `ball y r ⊆ U`, with `r > 0`,
is tangent at `x₀ ∈ frontier (ball y r)`, then the outward radial normal derivative
at `x₀` in direction `r⁻¹ • (x₀ - y)` is strictly positive, provided either `c = 0`
on `U` or `0 ≤ u x₀`. Here the boundary derivative is the Fréchet derivative
within `closure U`, evaluated on that normal; no ambient extension is required.
The positive dimension is the usual convention in the cited sources.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
§6.4.2, Hopf's Lemma, pp. 347–349, https://doi.org/10.1090/gsm/019;
D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Springer, 2001, §3.2, Lemma 3.4, p. 34, https://doi.org/10.1007/978-3-642-61798-0. -/
theorem_wanted hopf_boundary_point_lemma {n : ℕ} (hn : 0 < n) {U : Set (E n)}
    (hUb : Bornology.IsBounded U)
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ)
    (θ : ℝ) (L : (E n → ℝ) → E n → ℝ)
    (hL : IsUniformlyElliptic n U a b c θ L)
    (ha_cont : ∀ i j, ContinuousOn (a i j) U)
    (ha_bdd : ∀ i j, ∃ M : ℝ, ∀ x ∈ U, |a i j x| ≤ M)
    (hb_cont : ∀ i, ContinuousOn (b i) U)
    (hb_bdd : ∀ i, ∃ M : ℝ, ∀ x ∈ U, |b i x| ≤ M)
    (hc_cont : ContinuousOn c U) (hc_bdd : ∃ M : ℝ, ∀ x ∈ U, |c x| ≤ M)
    (hc_nonneg : ∀ x ∈ U, 0 ≤ c x)
    (u : E n → ℝ) (hu_C2 : ContDiffOn ℝ 2 u U)
    (hu_C1 : ContDiffOn ℝ 1 u (closure U)) (hLu : ∀ x ∈ U, L u x ≤ 0)
    {x₀ y : E n} {r : ℝ} (hx₀ : x₀ ∈ frontier U)
    (hmax : ∀ x ∈ U, u x < u x₀)
    (hr : 0 < r) (hball : Metric.ball y r ⊆ U)
    (htangent : x₀ ∈ frontier (Metric.ball y r))
    (hzero_or_nonneg : (∀ x ∈ U, c x = 0) ∨ 0 ≤ u x₀) :
    0 < fderivWithin ℝ u (closure U) x₀ (r⁻¹ • (x₀ - y))

end MathlibExt.Analysis.HopfBoundaryPointWanted
