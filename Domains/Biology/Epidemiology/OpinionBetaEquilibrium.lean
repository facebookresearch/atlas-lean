/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Beta equilibrium of the opinion Fokker–Planck equation

The opinion coordinate is `w ∈ [-1, 1]`, the compromise coefficient is `λ`, the
noise variance is `σSq`, and the squared diffusion profile is `1 - w²`. We take
the opinion equation as given and consider only its stationary density.

Source: M. Zanella, *Kinetic models for epidemic dynamics in the presence of opinion
polarization*, Bull. Math. Biol. 85 (2023), §2.2, equations (11)–(13),
<https://doi.org/10.1007/s11538-023-01147-2>.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OpinionFokkerPlanck

/-- The density of `w = 2x - 1` for `x` of law `Beta((1 + m) / ν, (1 - m) / ν)`.
The factor `1/2` is the Jacobian of the inverse affine map. The density is set to
zero off `(-1, 1)`, including at the endpoints, which does not assert boundedness
or any particular one-sided limit of the interior density there. -/
noncomputable def betaEquilibriumDensity (m ν w : ℝ) : ℝ :=
  1 / 2 * betaPDFReal ((1 + m) / ν) ((1 - m) / ν) ((1 + w) / 2)

/-- The bracket whose spatial derivative is the opinion Fokker–Planck operator;
its negative is the probability flux. Boundary conditions are traces of this
bracket from the interior, not evaluations of `deriv` at the endpoints. -/
noncomputable def fluxBracket (compromise σSq m : ℝ) (f : ℝ → ℝ) (w : ℝ) : ℝ :=
  compromise * (w - m) * f w + σSq / 2 * deriv (fun u => (1 - u ^ 2) * f u) w

private lemma shape_pos {m ν : ℝ} (hν : 0 < ν) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 + m) / ν ∧ 0 < (1 - m) / ν :=
  ⟨div_pos (by linarith [hm.1]) hν, div_pos (sub_pos.mpr hm.2) hν⟩

private lemma density_formula {m ν w : ℝ} (hν : 0 < ν) (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hw : w ∈ Ioo (-1 : ℝ) 1) :
    betaEquilibriumDensity m ν w =
      (1 + w) ^ ((1 + m) / ν - 1) * (1 - w) ^ ((1 - m) / ν - 1) /
        ((2 : ℝ) ^ (2 / ν - 1) * beta ((1 + m) / ν) ((1 - m) / ν)) := by
  have hl : 0 < 1 + w := by linarith [hw.1]
  have hr : 0 < 1 - w := sub_pos.mpr hw.2
  have hx : 0 < (1 + w) / 2 ∧ (1 + w) / 2 < 1 := by constructor <;> linarith
  obtain ⟨ha, hb⟩ := shape_pos hν hm
  have hB := (beta_pos ha hb).ne'
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ (2 / ν - 1) =
      2 * ((2 : ℝ) ^ ((1 + m) / ν - 1) * (2 : ℝ) ^ ((1 - m) / ν - 1)) := by
    rw [show 2 / ν - 1 = 1 + (((1 + m) / ν - 1) + ((1 - m) / ν - 1)) by ring,
      Real.rpow_add h2, Real.rpow_one, Real.rpow_add h2]
  rw [betaEquilibriumDensity, betaPDFReal, ite_eq_left hx,
    show 1 - (1 + w) / 2 = (1 - w) / 2 by ring,
    Real.div_rpow hl.le h2.le, Real.div_rpow hr.le h2.le, hpow]
  field_simp [(Real.rpow_pos_of_pos h2 _).ne']

private lemma weighted_hasDerivAt {m ν w : ℝ} (hν : 0 < ν) (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hw : w ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => (1 - u ^ 2) * betaEquilibriumDensity m ν u)
      (2 * (m - w) / ν * betaEquilibriumDensity m ν w) w := by
  let a := (1 + m) / ν
  let b := (1 - m) / ν
  let C := (2 : ℝ) ^ (2 / ν - 1) * beta a b
  have hl : 0 < 1 + w := by linarith [hw.1]
  have hr : 0 < 1 - w := sub_pos.mpr hw.2
  have hleft : HasDerivAt (fun u : ℝ => (1 + u) ^ a) (a * (1 + w) ^ (a - 1)) w := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id w).const_add 1).rpow_const (p := a) (Or.inl hl.ne'))
  have hright : HasDerivAt (fun u : ℝ => (1 - u) ^ b) (-b * (1 - w) ^ (b - 1)) w := by
    simpa only [neg_one_mul, id_eq] using
      (((hasDerivAt_id w).const_sub 1).rpow_const (p := b) (Or.inl hr.ne'))
  refine ((hleft.fun_mul hright).div_const C).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu
    have hlu : 0 < 1 + u := by linarith [hu.1]
    have hru : 0 < 1 - u := sub_pos.mpr hu.2
    rw [density_formula hν hm hu, show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]
    change (1 + u) * (1 - u) * ((1 + u) ^ (a - 1) * (1 - u) ^ (b - 1) / C) = _
    rw [Real.rpow_sub_one hlu.ne', Real.rpow_sub_one hru.ne']
    field_simp
  · rw [density_formula hν hm hw]
    change ((a * (1 + w) ^ (a - 1)) * (1 - w) ^ b + (1 + w) ^ a *
      (-b * (1 - w) ^ (b - 1))) / C =
      2 * (m - w) / ν * ((1 + w) ^ (a - 1) * (1 - w) ^ (b - 1) / C)
    have ha : (1 + w) ^ a = (1 + w) ^ (a - 1) * (1 + w) := by
      rw [← Real.rpow_add_one hl.ne', sub_add_cancel]
    have hb : (1 - w) ^ b = (1 - w) ^ (b - 1) * (1 - w) := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [ha, hb]
    have hcoeff : a * (1 - w) - b * (1 + w) = 2 * (m - w) / ν := by
      dsimp [a, b]
      ring
    rw [← hcoeff]
    ring

private lemma integral_density_mul {m ν : ℝ} (hν : 0 < ν) (hm : m ∈ Ioo (-1 : ℝ) 1)
    (g : ℝ → ℝ) :
    (∫ w in Icc (-1 : ℝ) 1, betaEquilibriumDensity m ν w * g w) =
      ∫ t, g (2 * t - 1) ∂betaMeasure ((1 + m) / ν) ((1 - m) / ν) := by
  obtain ⟨ha, hb⟩ := shape_pos hν hm
  let k := fun t : ℝ => betaPDFReal ((1 + m) / ν) ((1 - m) / ν) t * g (2 * t - 1)
  have hk (w : ℝ) : betaEquilibriumDensity m ν w * g w = (1 / 2) * k (1 / 2 * w + 1 / 2) := by
    dsimp [betaEquilibriumDensity, k]
    rw [show 1 / 2 * w + 1 / 2 = (1 + w) / 2 by ring,
      show 2 * ((1 + w) / 2) - 1 = w by ring, mul_assoc]
  rw [integral_betaMeasure ha hb, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add k (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)]
  norm_num [smul_eq_mul, ← mul_assoc]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in Ioc 0 1, k t) = ∫ t, k t
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    by_cases h : 0 < t ∧ t < 1
    · exact (ht ⟨h.1, h.2.le⟩).elim
    · simp [k, betaPDFReal, h]

private lemma integral_density_moments {m ν : ℝ} (hν : 0 < ν) (hm : m ∈ Ioo (-1 : ℝ) 1) :
    let f := betaEquilibriumDensity m ν
    (∫ w in Icc (-1 : ℝ) 1, f w) = 1 ∧
      (∫ w in Icc (-1 : ℝ) 1, w * f w) = m ∧
      (∫ w in Icc (-1 : ℝ) 1, w ^ 2 * f w) = ν / (2 + ν) + 2 / (2 + ν) * m ^ 2 := by
  obtain ⟨ha, hb⟩ := shape_pos hν hm
  let a := (1 + m) / ν
  let b := (1 - m) / ν
  let μ := betaMeasure a b
  have : IsProbabilityMeasure μ := isProbabilityMeasureBeta ha hb
  have hsum : a + b = 2 / ν := by dsimp [a, b]; ring
  have hmean : (∫ t, t ∂μ) = a / (a + b) := integral_id_betaMeasure ha hb
  have hsq : (∫ t, t ^ 2 ∂μ) = a * (a + 1) / ((a + b) * (a + b + 1)) :=
    integral_sq_betaMeasure ha hb
  have hi : Integrable (fun t : ℝ => t) μ := .of_integral_ne_zero (hmean ▸ (by positivity))
  have hi2 : Integrable (fun t : ℝ => t ^ 2) μ := .of_integral_ne_zero (hsq ▸ (by positivity))
  have hone := integrable_const (μ := μ) (1 : ℝ)
  have htwo : Integrable (fun t : ℝ => 2 * t) μ := hi.const_mul 2
  have hfour : Integrable (fun t : ℝ => 4 * t) μ := hi.const_mul 4
  have hquad : Integrable (fun t : ℝ => 4 * t ^ 2) μ := hi2.const_mul 4
  have hν2 : 2 + ν ≠ 0 := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      (integral_density_mul hν hm (fun _ => 1))
  · rw [show (fun w : ℝ => w * betaEquilibriumDensity m ν w) =
      (fun w => betaEquilibriumDensity m ν w * w) by funext w; exact mul_comm _ _]
    rw [integral_density_mul hν hm (fun t => t)]
    change (∫ t, 2 * t - 1 ∂μ) = m
    rw [integral_sub htwo hone, integral_const_mul, hmean, hsum]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp [a]
    field_simp
    ring
  · rw [show (fun w : ℝ => w ^ 2 * betaEquilibriumDensity m ν w) =
      (fun w => betaEquilibriumDensity m ν w * w ^ 2) by funext w; exact mul_comm _ _]
    rw [integral_density_mul hν hm (fun t => t ^ 2)]
    change (∫ t, (2 * t - 1) ^ 2 ∂μ) = _
    simp_rw [show ∀ t : ℝ, (2 * t - 1) ^ 2 = (4 * t ^ 2 - 4 * t) + 1 by intro t; ring]
    rw [integral_add (show Integrable (fun t : ℝ => 4 * t ^ 2 - 4 * t) μ from hquad.sub hfour)
      hone, integral_sub hquad hfour, integral_const_mul, integral_const_mul, hmean, hsq, hsum]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp [a]
    field_simp
    ring

/-- **Beta equilibrium of the opinion equation** (Zanella, §2.2, (11)–(13)).
For positive compromise coefficient `c` and noise variance `σSq`, and `-1 < m < 1`,
put `ν = σSq / c`. On `(-1,1)` the equilibrium
is strictly positive and has the stated beta density. The weighted density
`(1 - w²) f(w)` is differentiable there, and the flux bracket vanishes, as does
its derivative. No flux crosses the endpoints: the flux bracket tends to zero
from inside at both ends. The density has unit mass on `[-1,1]`, mean `m`, and
second moment `ν / (2 + ν) + 2 m² / (2 + ν)`. -/
theorem beta_equilibrium {compromise σSq m : ℝ} (hc : 0 < compromise) (hσSq : 0 < σSq)
    (hm : m ∈ Ioo (-1 : ℝ) 1) :
    let ν := σSq / compromise
    let f := betaEquilibriumDensity m ν
    let j := fluxBracket compromise σSq m f
    (∀ w ∈ Ioo (-1 : ℝ) 1,
      f w = (1 + w) ^ ((1 + m) / ν - 1) * (1 - w) ^ ((1 - m) / ν - 1) /
        ((2 : ℝ) ^ (2 / ν - 1) * beta ((1 + m) / ν) ((1 - m) / ν))) ∧
    (∀ w ∈ Ioo (-1 : ℝ) 1, 0 < f w ∧ DifferentiableAt ℝ (fun u => (1 - u ^ 2) * f u) w ∧
      j w = 0 ∧ HasDerivAt j 0 w) ∧
    Tendsto j (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 0) ∧
    Tendsto j (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 0) ∧
    (∫ w in Icc (-1 : ℝ) 1, f w) = 1 ∧
    (∫ w in Icc (-1 : ℝ) 1, w * f w) = m ∧
    (∫ w in Icc (-1 : ℝ) 1, w ^ 2 * f w) = ν / (2 + ν) + 2 / (2 + ν) * m ^ 2 := by
  intro ν f j
  have hν : 0 < ν := div_pos hσSq hc
  obtain ⟨ha, hb⟩ := shape_pos hν hm
  have hflux (w : ℝ) (hw : w ∈ Ioo (-1 : ℝ) 1) : j w = 0 := by
    change fluxBracket compromise σSq m f w = 0
    rw [fluxBracket, (weighted_hasDerivAt hν hm hw).deriv, ← mul_assoc]
    have hscale : σSq / 2 * (2 * (m - w) / ν) = compromise * (m - w) := by
      dsimp [ν]
      field_simp
    rw [hscale]
    ring
  have htrace (w : ℝ) : Tendsto j (𝓝[Ioo (-1 : ℝ) 1] w) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := w) (s := Ioo (-1 : ℝ) 1)] with x hx
    exact (hflux x hx).symm
  refine ⟨fun w hw => density_formula hν hm hw, ?_, htrace _, htrace _,
    integral_density_moments hν hm⟩
  intro w hw
  have hx : 0 < (1 + w) / 2 ∧ (1 + w) / 2 < 1 := by constructor <;> linarith [hw.1, hw.2]
  refine ⟨mul_pos (by norm_num) (betaPDFReal_pos hx.1 hx.2 ha hb),
    (weighted_hasDerivAt hν hm hw).differentiableAt, hflux w hw, ?_⟩
  apply (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hw] with x hx
  exact hflux x hx

end OpinionFokkerPlanck
