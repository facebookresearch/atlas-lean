/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# The Berry–Levinsohn–Pakes random-coefficients logit demand model

A market has `J ≥ 1` inside products and an outside option. Product `j` has observed
characteristics `x_j ∈ ℝ^K`, price `p_j` and unobserved demand shifter `ξ_j`, and mean utility
`δ_j = x_jᵀ β - α p_j + ξ_j`. Consumer tastes `ν ∈ ℝ^D` have a probability distribution `P_ν`,
and a measurable interaction term `μ(x_j, p_j, ν; θ₂)` gives consumer `ν` the conditional logit
choice probabilities
`s_j(δ, ν) = exp(δ_j + μ(x_j, p_j, ν; θ₂)) / (1 + ∑_k exp(δ_k + μ(x_k, p_k, ν; θ₂)))`,
with the outside option normalized to `δ_0 = 0` and `μ_0 = 0`. The market shares are their
integrals against `P_ν`. They lie in the open simplex: every share is positive and they sum to
less than one, so the outside option has a positive share.

The source integrates i.i.d. type-I extreme-value taste shocks `ε_ij` out analytically to obtain
the conditional logit probabilities. Here the model is recorded through those probabilities;
the shocks themselves are not modelled.

## Main definitions

* `BLPDemandModel`: the data of the model.
* `BLPDemandModel.meanUtility`, `BLPDemandModel.choiceProb`, `BLPDemandModel.marketShare` and
  `BLPDemandModel.outsideShare`: mean utilities, conditional logit choice probabilities, market
  shares and the outside share.
* `openSimplex`: the open probability simplex `Δ_{++}^J`.

## Main results

* `BLPDemandModel.marketShare_mem_openSimplex`: the market shares lie in `Δ_{++}^J` and the
  outside share is positive.

## References

* S. Berry, J. Levinsohn and A. Pakes, *Automobile Prices in Market Equilibrium*,
  Econometrica 63 (1995) 841–890, <https://doi.org/10.2307/2171802>: Section 2 (Equations
  (2.1)–(2.5), the outside alternative, market shares as integrals over consumer
  characteristics, random coefficients) and Section 6 (Equations (6.1), (6.2), (6.6) and (6.7),
  the utility `δ_j + μ_ij + ε_ij`, the mean utility, and the conditional and integrated logit
  market shares).
* S. T. Berry, *Estimating Discrete-Choice Models of Product Differentiation*, RAND J. Econ. 25
  (1994) 242–262, <https://doi.org/10.2307/2555829>, Sections 2–3.
-/

namespace Domains.Economics.IndustrialOrganization.BLPDemand

open MeasureTheory

@[expose] public section

/-- **BLP random-coefficients logit demand model** (Berry, Levinsohn and Pakes 1995, Sections 2
and 6). The data of a market with `J ≥ 1` inside products and an outside option: observed
characteristics `x_j ∈ ℝ^K`, prices `p_j`, unobserved demand shifters `ξ_j`, the mean-utility
coefficients `β ∈ ℝ^K` and `α`, a probability distribution `P_ν` of consumer tastes `ν ∈ ℝ^D`,
and a taste-interaction term `μ(x_j, p_j, ν; θ₂)` with parameter `θ₂ ∈ Θ`, measurable in `ν`.
The mean utilities, conditional logit choice probabilities, market shares and outside share of
the model are `meanUtility`, `choiceProb`, `marketShare` and `outsideShare`. The source's
i.i.d. type-I extreme-value taste shocks `ε_ij` enter only through the conditional logit
probabilities `choiceProb`, which the source obtains by integrating them out; they are not
modelled here. -/
structure BLPDemandModel (J K D : ℕ) (Θ : Type*) where
  /-- There is at least one inside product. -/
  one_le : 1 ≤ J
  /-- The observed characteristics `x_j ∈ ℝ^K` of product `j`. -/
  x : Fin J → Fin K → ℝ
  /-- The price `p_j` of product `j`. -/
  p : Fin J → ℝ
  /-- The unobserved demand shifter `ξ_j` of product `j`. -/
  ξ : Fin J → ℝ
  /-- The coefficients `β ∈ ℝ^K` of the characteristics in the mean utility. -/
  β : Fin K → ℝ
  /-- The price coefficient `α` in the mean utility. -/
  α : ℝ
  /-- The distribution `P_ν` of consumer tastes `ν ∈ ℝ^D`. -/
  Pν : Measure (Fin D → ℝ)
  /-- The taste distribution is a probability measure. -/
  isProbabilityMeasure_Pν : IsProbabilityMeasure Pν
  /-- The taste-interaction term `μ(x_j, p_j, ν; θ₂)`. -/
  μ : (Fin K → ℝ) → ℝ → (Fin D → ℝ) → Θ → ℝ
  /-- The taste-interaction term is measurable in the tastes `ν`. -/
  measurable_μ : ∀ xj pj θ₂, Measurable fun ν => μ xj pj ν θ₂

attribute [instance] BLPDemandModel.isProbabilityMeasure_Pν

/-- **The open probability simplex** `Δ_{++}^J`: the vectors `s ∈ (0, 1)^J` with
`∑_j s_j < 1`. -/
def openSimplex (J : ℕ) : Set (Fin J → ℝ) :=
  {s | (∀ j, s j ∈ Set.Ioo 0 1) ∧ ∑ j, s j < 1}

namespace BLPDemandModel

variable {J K D : ℕ} {Θ : Type*} (M : BLPDemandModel J K D Θ)

/-- **Mean utility** of product `j`: `δ_j = x_jᵀ β - α p_j + ξ_j`.

Source: Berry, Levinsohn and Pakes (1995), Equation (6.2). -/
def meanUtility (j : Fin J) : ℝ :=
  (∑ k, M.x j k * M.β k) - M.α * M.p j + M.ξ j

/-- **Conditional logit choice probability** of product `j` for a consumer with tastes `ν`, at
mean utilities `δ ∈ ℝ^J` and parameter `θ₂`:
`exp(δ_j + μ(x_j, p_j, ν; θ₂)) / (1 + ∑_k exp(δ_k + μ(x_k, p_k, ν; θ₂)))`, the outside option
having `δ_0 = 0` and `μ_0 = 0`.

Source: Berry, Levinsohn and Pakes (1995), Equation (6.6). -/
noncomputable def choiceProb (θ₂ : Θ) (δ : Fin J → ℝ) (ν : Fin D → ℝ) (j : Fin J) : ℝ :=
  Real.exp (δ j + M.μ (M.x j) (M.p j) ν θ₂) /
    (1 + ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂))

/-- **Market share** of product `j` at mean utilities `δ ∈ ℝ^J` and parameter `θ₂`: the integral
`s_j(δ; θ₂) = ∫ s_j(δ, ν) dP_ν(ν)` of the conditional logit choice probability against the
taste distribution.

Source: Berry, Levinsohn and Pakes (1995), Equations (2.2) and (6.7). -/
noncomputable def marketShare (θ₂ : Θ) (δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∫ ν, M.choiceProb θ₂ δ ν j ∂M.Pν

/-- **Outside share** at mean utilities `δ ∈ ℝ^J` and parameter `θ₂`:
`s_0(δ; θ₂) = 1 - ∑_j s_j(δ; θ₂)`.

Source: Berry, Levinsohn and Pakes (1995), Section 2 (the outside alternative). -/
noncomputable def outsideShare (θ₂ : Θ) (δ : Fin J → ℝ) : ℝ :=
  1 - ∑ j, M.marketShare θ₂ δ j

private theorem denom_pos (θ₂ : Θ) (δ : Fin J → ℝ) (ν : Fin D → ℝ) :
    0 < 1 + ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂) := by
  have : 0 ≤ ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂) :=
    Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  linarith

private theorem choiceProb_pos (θ₂ : Θ) (δ : Fin J → ℝ) (ν : Fin D → ℝ) (j : Fin J) :
    0 < M.choiceProb θ₂ δ ν j :=
  div_pos (Real.exp_pos _) (M.denom_pos θ₂ δ ν)

/-- The conditional choice probabilities and the conditional outside probability
`1 / (1 + ∑_k exp(δ_k + μ_k))` add up to one. -/
private theorem sum_choiceProb (θ₂ : Θ) (δ : Fin J → ℝ) (ν : Fin D → ℝ) :
    ∑ j, M.choiceProb θ₂ δ ν j =
      1 - 1 / (1 + ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂)) := by
  have hd := (M.denom_pos θ₂ δ ν).ne'
  simp only [choiceProb, ← Finset.sum_div]
  field_simp
  ring

private theorem measurable_choiceProb (θ₂ : Θ) (δ : Fin J → ℝ) (j : Fin J) :
    Measurable fun ν => M.choiceProb θ₂ δ ν j := by
  have hterm : ∀ k : Fin J, Measurable fun ν => Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂) :=
    fun k => Real.measurable_exp.comp (measurable_const.add (M.measurable_μ _ _ θ₂))
  exact (hterm j).div (measurable_const.add (Finset.measurable_sum _ fun k _ => hterm k))

private theorem measurable_outsideProb (θ₂ : Θ) (δ : Fin J → ℝ) :
    Measurable fun ν => 1 / (1 + ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂)) := by
  have hterm : ∀ k : Fin J, Measurable fun ν => Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂) :=
    fun k => Real.measurable_exp.comp (measurable_const.add (M.measurable_μ _ _ θ₂))
  exact measurable_const.div (measurable_const.add (Finset.measurable_sum _ fun k _ => hterm k))

/-- A measurable function with values in `[0, 1]` is integrable against the taste
distribution. -/
private theorem integrable_of_unit {f : (Fin D → ℝ) → ℝ} (hf : Measurable f)
    (h0 : ∀ ν, 0 ≤ f ν) (h1 : ∀ ν, f ν ≤ 1) : Integrable f M.Pν := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ν => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 ν)]
  exact h1 ν

/-- A measurable function that is positive everywhere has a positive integral against the taste
distribution, if it is integrable. -/
private theorem integral_pos_of_pos {f : (Fin D → ℝ) → ℝ} (hfi : Integrable f M.Pν)
    (hpos : ∀ ν, 0 < f ν) : 0 < ∫ ν, f ν ∂M.Pν := by
  rw [integral_pos_iff_support_of_nonneg (fun ν => (hpos ν).le) hfi]
  have hs : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun ν => (hpos ν).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- **The BLP market shares lie in the open simplex** (Berry, Levinsohn and Pakes 1995,
Section 6): for every parameter `θ₂` and mean utilities `δ ∈ ℝ^J`, every market share
`s_j(δ; θ₂)` lies in `(0, 1)`, the shares sum to less than one, and the outside share
`s_0(δ; θ₂) = 1 - ∑_j s_j(δ; θ₂)` is positive.

Source: Berry, Levinsohn and Pakes (1995), Equations (6.6) and (6.7), with the remark after (6.7)
that the simulated shares are positive; the bounds for the integrated shares are derived
here. -/
theorem marketShare_mem_openSimplex (θ₂ : Θ) (δ : Fin J → ℝ) :
    M.marketShare θ₂ δ ∈ openSimplex J ∧ 0 < M.outsideShare θ₂ δ := by
  set d : (Fin D → ℝ) → ℝ := fun ν => 1 + ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂)
    with hd_def
  have hpos := M.choiceProb_pos θ₂ δ
  have hsum := M.sum_choiceProb θ₂ δ
  have hle1 : ∀ ν j, M.choiceProb θ₂ δ ν j ≤ 1 := by
    intro ν j
    have hq : 0 < 1 / d ν := one_div_pos.mpr (M.denom_pos θ₂ δ ν)
    have hsingle : M.choiceProb θ₂ δ ν j ≤ ∑ i, M.choiceProb θ₂ δ ν i :=
      Finset.single_le_sum (fun i _ => (hpos ν i).le) (Finset.mem_univ j)
    have := hsum ν
    linarith
  have hint : ∀ j, Integrable (fun ν => M.choiceProb θ₂ δ ν j) M.Pν := fun j =>
    M.integrable_of_unit (M.measurable_choiceProb θ₂ δ j) (fun ν => (hpos ν j).le)
      (fun ν => hle1 ν j)
  have hout_int : Integrable (fun ν => 1 / d ν) M.Pν :=
    M.integrable_of_unit (M.measurable_outsideProb θ₂ δ)
      (fun ν => (one_div_pos.mpr (M.denom_pos θ₂ δ ν)).le)
      (fun ν => by
        have h := M.denom_pos θ₂ δ ν
        have : 1 ≤ d ν := by
          have : 0 ≤ ∑ k, Real.exp (δ k + M.μ (M.x k) (M.p k) ν θ₂) :=
            Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
          simp only [hd_def]
          linarith
        exact (div_le_one h).mpr this)
  have hout_pos : 0 < ∫ ν, 1 / d ν ∂M.Pν :=
    M.integral_pos_of_pos hout_int fun ν => one_div_pos.mpr (M.denom_pos θ₂ δ ν)
  have htotal : ∑ j, M.marketShare θ₂ δ j = 1 - ∫ ν, 1 / d ν ∂M.Pν := by
    simp only [marketShare]
    rw [← integral_finsetSum _ fun j _ => hint j]
    simp only [hsum]
    rw [integral_sub (integrable_const 1) hout_int, integral_const, probReal_univ, one_smul]
  have hshare_pos : ∀ j, 0 < M.marketShare θ₂ δ j := fun j =>
    M.integral_pos_of_pos (hint j) fun ν => hpos ν j
  have hlt : ∑ j, M.marketShare θ₂ δ j < 1 := by linarith
  refine ⟨⟨fun j => ⟨hshare_pos j, ?_⟩, hlt⟩, ?_⟩
  · have hsingle : M.marketShare θ₂ δ j ≤ ∑ i, M.marketShare θ₂ δ i :=
      Finset.single_le_sum (fun i _ => (hshare_pos i).le) (Finset.mem_univ j)
    linarith
  · simp only [outsideShare]
    linarith

end BLPDemandModel

end

end Domains.Economics.IndustrialOrganization.BLPDemand
