/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Absolute risk with competing mortality

Relative risk, conditioning on remaining at risk, and the at-risk covariate law support
the competing-risk absolute-risk formula, baseline calibration, and a bound for replacing
the covariate law. The proof uses the two hazard-balance identities and absolute continuity
of interval-integral primitives.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ProbabilityTheory

namespace WantedExt.Biology.AbsoluteRiskCompetingMortalityWanted

/-- The multivariate relative risk `exp (∑ k, β k * z k)` of a covariate vector `z` (genetic and
environmental risk factors and their interaction terms) with log hazard ratios `β`. -/
public noncomputable def relativeRisk {K : ℕ} (β z : Fin K → ℝ) : ℝ :=
  Real.exp (∑ k, β k * z k)

/-- The law `μ` conditioned on the at-risk event `{ω | a < τ ω}`, where `τ ω` is the age of the
first event (disease or death from other causes): `μ[|{ω | a < τ ω}]`, the normalised
restriction `(μ {ω | a < τ ω})⁻¹ • μ.restrict {ω | a < τ ω}`, which is the zero measure when
that event has measure `0` or `∞`. -/
public noncomputable def atRiskMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ : Ω → ℝ) (a : ℝ) : Measure Ω :=
  μ[|{ω | a < τ ω}]

/-- The law of the covariate vector `X` in the at-risk population at age `a`: the pushforward
`Measure.map X (atRiskMeasure ν τ a)` of `ν` conditioned on `{ω | a < τ ω}`; when `X` is not
almost everywhere measurable under that law, `Measure.map` gives the zero measure if the law
is zero and otherwise a point mass at an arbitrary point. -/
public noncomputable def atRiskCovariateLaw {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (τ : Ω → ℝ) (X : Ω → Fin K → ℝ) (a : ℝ) :
    Measure (Fin K → ℝ) :=
  Measure.map X (atRiskMeasure ν τ a)

private theorem exp_ac {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨L, hL⟩ := ((Real.contDiff_exp : ContDiff ℝ 1 Real.exp).contDiffOn
    (s := Icc (-C) C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hL.comp_absolutelyContinuousOnInterval (fun x hx => by
    have := hC x hx
    simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using this) hf
private theorem integral_equation_exp {a b : ℝ} (hab : a ≤ b) (H S : ℝ → ℝ)
    (hH : IntervalIntegrable H volume a b) (hS : Measurable S)
    (hbound : ∀ x, ‖S x‖ ≤ 1)
    (hEq : ∀ x ∈ Icc a b, S x = 1 - ∫ t in a..x, H t * S t) :
    ∀ x ∈ Icc a b, S x = Real.exp (-(∫ t in a..x, H t)) := by
  have hHS : IntervalIntegrable (fun t => H t * S t) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hH).mul_bdd
      hS.aestronglyMeasurable (Filter.Eventually.of_forall hbound))
  let G := fun x => 1 - ∫ t in a..x, H t * S t
  let A := fun x => ∫ t in a..x, H t
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ))).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hconst.fun_sub (hHS.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hA : AbsolutelyContinuousOnInterval A a b :=
    hH.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hzero : ∀ᵐ x, x ∈ uIcc a b →
      HasDerivAt (fun x => G x * Real.exp (A x)) 0 x := by
    filter_upwards [hHS.ae_hasDerivAt_integral, hH.ae_hasDerivAt_integral] with x hx hy hm
    have hg : HasDerivAt G (-(H x * S x)) x := by
      simpa only [G, Pi.sub_def, zero_sub] using
        (hasDerivAt_const x (1 : ℝ)).sub (hx hm a (by simp))
    have ha : HasDerivAt A (H x) x := hy hm a (by simp)
    have he : S x = G x := hEq x (by simpa [uIcc_of_le hab] using hm)
    convert hg.mul ha.exp using 1
    rw [he]
    ring
  obtain ⟨C, hC⟩ := (hG.fun_mul (exp_ac hA)).const_of_ae_hasDerivAt_zero hzero
  have hCa : C = 1 := by simpa [G, A] using (hC a (by simp)).symm
  intro x hx
  have hp : G x * Real.exp (A x) = 1 := by
    simpa [hCa] using hC x (by simpa [uIcc_of_le hab] using hx)
  rw [hEq x hx]
  change G x = Real.exp (-A x)
  apply (mul_left_inj' (Real.exp_ne_zero (A x))).mp
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact hp

/-- **Competing-risk absolute risk from cause-specific hazards, with baseline calibration.**
For a person with covariates `z`, `μ` is the event law, `τ` is the age of the first disease or
other-cause death,
and `disease = true` marks disease as that first event. The disease hazard is proportional,
`I u w = I₀ u * relativeRisk β w` for every age `u` and covariate vector `w`, and the horizon
`s` is nonnegative. Only events through `a + s` matter;
no event by that age may be recorded by any larger value of `τ`. The two hazard-balance
assumptions express cause-specific incidence as hazard times the probability of remaining
free of both events, without an independence assumption. Nonnegative, interval-integrable
hazards, measurable observations, nonzero conditioning probabilities, and a finite relative
risk mean make the source's probabilities and integrals well-defined.

Write `P` for the real-valued conditional law `(atRiskMeasure μ τ a).real`, `m` for the
other-cause mortality hazard, and `F_a` for `atRiskCovariateLaw ν τpop X a`, where the
probability measure `ν` is the law of the underlying population, `τpop` its first-event age and
`X` its covariate vector. The hazard-balance assumptions say that for every `t` in `[a, a + s]`,
`P {τ ≤ t, disease = true} = ∫ u in a..t, I u z * P {u < τ}` and
`P {τ ≤ t, disease = false} = ∫ u in a..t, m u z * P {u < τ}`, and the registry incidence
`Ibar` is the at-risk mean `∫ ω, I a (X ω) ∂(atRiskMeasure ν τpop a)`. Then a unit increase in
coordinate `k`, holding the other coordinates fixed, multiplies the hazard by `exp (β k)`; for
every `u` in `[a, a + s]`, `P {u < τ} = exp (-∫ v in a..u, (I v z + m v z))`; the conditional
disease probability `P {a ≤ τ ≤ a + s, disease = true}` equals
`∫ u in a..(a + s), I u z * exp (-∫ v in a..u, (I v z + m v z))`;
`Ibar = I₀ a * ∫ w, relativeRisk β w ∂F_a`; and `I₀ a = Ibar / ∫ w, relativeRisk β w ∂F_a`.

Finally, for every probability law `F` on covariate vectors under which `relativeRisk β` is
integrable and every `ε ≥ 0`, if `|∫ w, relativeRisk β w ∂F_a - ∫ w, relativeRisk β w ∂F| ≤ ε`
then `|Ibar - I₀ a * ∫ w, relativeRisk β w ∂F| ≤ I₀ a * ε`: replacing `F_a` by `F` costs at
most `I₀ a * ε`. In the
source this replacement is an approximation for relatively rare disease, fixed risk factors,
and modest disease and mortality effects. No quantitative threshold is supplied there, and
no exact age-invariance conclusion is asserted from those qualitative conditions.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 1 and the absolute-risk estimation section, https://doi.org/10.1038/nrg.2016.27. -/
public theorem absoluteRisk_eq_integral_and_baseline_calibration
    {K : ℕ} {Ω Ωpop : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωpop]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ωpop) [IsProbabilityMeasure ν]
    (τ : Ω → ℝ) (disease : Ω → Bool) (τpop : Ωpop → ℝ)
    (X : Ωpop → Fin K → ℝ) (β z : Fin K → ℝ)
    (I : ℝ → (Fin K → ℝ) → ℝ) (I₀ : ℝ → ℝ)
    (m : ℝ → (Fin K → ℝ) → ℝ) (Ibar a s : ℝ)
    (hs : 0 ≤ s) (hτ : Measurable τ) (hdisease : Measurable disease)
    (hτpop : Measurable τpop) (hX : Measurable X)
    (hci : μ {ω | a < τ ω} ≠ 0) (hciPop : ν {ω | a < τpop ω} ≠ 0)
    (hPH : ∀ u w, I u w = I₀ u * relativeRisk β w)
    (hI₀nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hmnonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u z)
    (hI₀int : IntervalIntegrable I₀ volume a (a + s))
    (hmint : IntervalIntegrable (fun u => m u z) volume a (a + s))
    (hDisease : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = true} =
        ∫ u in a..t, I u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMortality : ∀ t ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | τ ω ≤ t ∧ disease ω = false} =
        ∫ u in a..t, m u z * (atRiskMeasure μ τ a).real {ω | u < τ ω})
    (hMean : Ibar = ∫ ω, I a (X ω) ∂atRiskMeasure ν τpop a)
    (hMoment : Integrable (relativeRisk β) (atRiskCovariateLaw ν τpop X a)) :
    (∀ u w k, I u (Function.update w k (w k + 1)) = I u w * Real.exp (β k)) ∧
    (∀ u ∈ Icc a (a + s),
      (atRiskMeasure μ τ a).real {ω | u < τ ω} =
        Real.exp (-(∫ v in a..u, I v z + m v z))) ∧
    ((atRiskMeasure μ τ a).real
        {ω | a ≤ τ ω ∧ τ ω ≤ a + s ∧ disease ω = true} =
      ∫ u in a..(a + s), I u z * Real.exp (-(∫ v in a..u, I v z + m v z))) ∧
    (Ibar = I₀ a * ∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) ∧
    (I₀ a = Ibar / (∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a)) ∧
    (∀ (F : Measure (Fin K → ℝ)), IsProbabilityMeasure F →
      Integrable (relativeRisk β) F → ∀ ε : ℝ, 0 ≤ ε →
      |(∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a) -
        (∫ w, relativeRisk β w ∂F)| ≤ ε →
      |Ibar - I₀ a * (∫ w, relativeRisk β w ∂F)| ≤ I₀ a * ε)
    := by
  classical
  let P := atRiskMeasure μ τ a
  let Q := atRiskMeasure ν τpop a
  have : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure hci
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    change ν[Set.univ | {ω | a < τpop ω}] = 1
    rw [← ProbabilityTheory.cond_inter_self
      (measurableSet_lt measurable_const hτpop) Set.univ ν]
    simpa only [inter_univ] using
      ProbabilityTheory.cond_apply_self hciPop (measure_ne_top ν _)
  have hI : IntervalIntegrable (fun u => I u z) volume a (a + s) := by
    simpa only [hPH] using hI₀int.mul_const (relativeRisk β z)
  have hsurv : ∀ u ∈ Icc a (a + s), P.real {ω | u < τ ω} =
      Real.exp (-(∫ v in a..u, I v z + m v z)) := by
    let S := fun u => P.real {ω | u < τ ω}
    have hSanti : Antitone S := fun u v huv =>
      measureReal_mono (fun ω hω => lt_of_le_of_lt huv hω)
    have hbound : ∀ u, ‖S u‖ ≤ 1 := by
      intro u
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    apply integral_equation_exp (by linarith) (fun u => I u z + m u z) S
      (hI.add hmint) hSanti.measurable hbound
    intro t ht
    have hsets : {ω | τ ω ≤ t} =
        {ω | τ ω ≤ t ∧ disease ω = true} ∪ {ω | τ ω ≤ t ∧ disease ω = false} := by
      ext ω
      cases h : disease ω <;> simp [h]
    have hdis : Disjoint {ω | τ ω ≤ t ∧ disease ω = true}
        {ω | τ ω ≤ t ∧ disease ω = false} := by
      apply disjoint_left.mpr
      intro ω h₁ h₂
      exact Bool.false_ne_true (h₂.2.symm.trans h₁.2)
    have hms : MeasurableSet {ω | τ ω ≤ t ∧ disease ω = false} :=
      (measurableSet_le hτ measurable_const).inter
        (measurableSet_eq_fun hdisease measurable_const)
    have hcomp : {ω | τ ω ≤ t}ᶜ = {ω | t < τ ω} := by
      ext ω
      simp
    have he := measureReal_compl (μ := P) (s := {ω | τ ω ≤ t})
      (measurableSet_le hτ measurable_const)
    rw [hcomp, hsets, measureReal_union hdis hms, hDisease t ht, hMortality t ht] at he
    have hsub : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a (a + s) →
        IntervalIntegrable f volume a t := fun hf => hf.mono_set <|
      by
        rw [uIcc_of_le (by linarith : a ≤ a + s), uIcc_of_le ht.1]
        exact Icc_subset_Icc le_rfl ht.2
    have hiS : IntervalIntegrable (fun u => I u z * S u) volume a t :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hsub hI)).mul_bdd
        hSanti.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hbound))
    have hmS : IntervalIntegrable (fun u => m u z * S u) volume a t := by
      apply intervalIntegrable_iff.mpr
      refine (intervalIntegrable_iff.mp (hsub hmint)).mono'
        ((intervalIntegrable_iff.mp (hsub hmint)).aestronglyMeasurable.mul
          hSanti.measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hum : u ∈ Icc a (a + s) := by
        rw [uIoc_of_le ht.1] at hu
        exact ⟨hu.1.le, hu.2.trans ht.2⟩
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hmnonneg u hum)]
      exact mul_le_of_le_one_right (hmnonneg u hum) (hbound u)
    simpa only [S, P, probReal_univ, add_mul,
      intervalIntegral.integral_add hiS hmS] using he
  have hcal : Ibar = I₀ a * ∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a := by
    rw [hMean]
    simp_rw [hPH]
    rw [integral_const_mul]
    congr 1
    exact (integral_map hX.aemeasurable hMoment.aestronglyMeasurable).symm
  have : IsProbabilityMeasure (atRiskCovariateLaw ν τpop X a) :=
    by change IsProbabilityMeasure (Measure.map X Q); infer_instance
  have hpos : 0 < ∫ w, relativeRisk β w ∂atRiskCovariateLaw ν τpop X a :=
    integral_exp_pos hMoment
  refine ⟨?_, hsurv, ?_, hcal, ?_, ?_⟩
  · intro u w k
    have hupdate : (fun j => β j * Function.update w k (w k + 1) j) =
        Function.update (fun j => β j * w j) k (β k * (w k + 1)) := by
      funext j
      by_cases hj : j = k <;> simp [hj]
    have hsum : (∑ j, β j * Function.update w k (w k + 1) j) =
        (∑ j, β j * w j) + β k := by
      rw [hupdate, Finset.sum_update_of_mem (Finset.mem_univ k)]
      have hh := Finset.add_sum_erase Finset.univ (fun j => β j * w j) (Finset.mem_univ k)
      rw [Finset.sdiff_singleton_eq_erase]
      linarith
    simp only [hPH, relativeRisk, hsum, Real.exp_add]
    ring
  · have hms : MeasurableSet {ω | a < τ ω} := measurableSet_lt measurable_const hτ
    have hset : {ω | a < τ ω} ∩ {ω | a ≤ τ ω ∧ τ ω ≤ a + s ∧ disease ω = true} =
        {ω | a < τ ω} ∩ {ω | τ ω ≤ a + s ∧ disease ω = true} := by
      ext ω
      constructor
      · rintro ⟨ha, _, ht, hd⟩
        exact ⟨ha, ht, hd⟩
      · rintro ⟨ha, ht, hd⟩
        exact ⟨ha, ha.le, ht, hd⟩
    have he : P.real {ω | a ≤ τ ω ∧ τ ω ≤ a + s ∧ disease ω = true} =
        P.real {ω | τ ω ≤ a + s ∧ disease ω = true} := by
      simp only [P, Measure.real, atRiskMeasure, ProbabilityTheory.cond_apply hms, hset]
    rw [he, hDisease (a + s) ⟨by linarith, le_rfl⟩]
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg (fun x => I u z * x)
      (hsurv u (by simpa [uIcc_of_le (by linarith : a ≤ a + s)] using hu))
  · exact (eq_div_iff hpos.ne').mpr hcal.symm
  · intro F _ _ ε _ hε
    rw [hcal, ← mul_sub, abs_mul, abs_of_nonneg (hI₀nonneg a ⟨le_rfl, by linarith⟩)]
    exact mul_le_mul_of_nonneg_left hε (hI₀nonneg a ⟨le_rfl, by linarith⟩)

end WantedExt.Biology.AbsoluteRiskCompetingMortalityWanted
