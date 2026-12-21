/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.Lukacs
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.GammaMomentMatching
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Tactic

/-! # Checks for the sum–proportion characterization -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.Lukacs Set
namespace MathlibExtTest.Probability.Lukacs

private abbrev splitPair (z : ℝ × ℝ) := (z.1 + z.2, z.1 / (z.1 + z.2))

-- Shapes 2 and 3, common rate 7: both the sum and the share are obtained from the actual pair.
example : ((gammaMeasure 2 7).prod (gammaMeasure 3 7)).map splitPair =
    (gammaMeasure 5 7).prod (betaMeasure 2 3) := by
  convert map_sum_share_gamma (a := 2) (b := 3) (r := 7) (by norm_num) (by norm_num) (by norm_num)
    using 1; norm_num

-- The regression constants give back the input shapes without using the rate.
example : let a := ∫ x, x ∂betaMeasure 2 3
    let d := ∫ x, x * (1 - x) ∂betaMeasure 2 3
    let k := a * (1 - a) / d - 1
    a / k = 2 ∧ (1 - a) / k = 3 := by
  dsimp only; rw [integral_id_betaMeasure (by norm_num) (by norm_num),
    integral_mul_one_sub_betaMeasure (by norm_num) (by norm_num)]; norm_num

private lemma positive (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  have h : ∀ᵐ x ∂gammaMeasure a r, x ≠ 0 :=
    (Measure.ae_ne (volume : Measure ℝ) 0).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [h, ae_nonneg_gammaMeasure a r] with x hn hnn using lt_of_le_of_ne hnn hn.symm

-- Rate is essential. Independent exponentials of rates 1 and 2 cannot have independent sum
-- and share. The mean divided by the variance forces any putative common rate to equal both.
example : ¬ IndepFun (fun z : ℝ × ℝ ↦ z.1 + z.2) (fun z ↦ z.1 / (z.1 + z.2))
    ((gammaMeasure 1 1).prod (gammaMeasure 1 2)) := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) := isProbabilityMeasure_gammaMeasure one_pos one_pos
  have : IsProbabilityMeasure (gammaMeasure 1 2) :=
    isProbabilityMeasure_gammaMeasure one_pos (by norm_num)
  let P := (gammaMeasure 1 1).prod (gammaMeasure 1 2)
  have h1 : HasLaw Prod.fst (gammaMeasure 1 1) P := measurePreserving_fst.hasLaw
  have h2 : HasLaw Prod.snd (gammaMeasure 1 2) P := measurePreserving_snd.hasLaw
  have hx : ∀ᵐ ω ∂P, 0 < ω.1 := (h1.ae_iff (p := fun x ↦ 0 < x) (by fun_prop)).2 (positive ..)
  have hy : ∀ᵐ ω ∂P, 0 < ω.2 := (h2.ae_iff (p := fun x ↦ 0 < x) (by fun_prop)).2 (positive ..)
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  intro h; rcases (indep_sum_share_iff measurable_fst measurable_snd hx hy hi).1 h with
    ⟨x, _, y, _, e1, _⟩ | ⟨a, ha, b, hb, r, hr, e1, e2⟩
  · have e := congrArg (variance id) (h1.map_eq.symm.trans e1.map_eq)
    rw [variance_id_gammaMeasure one_pos one_pos, variance_dirac] at e; norm_num at e
  · have rate {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (e : gammaMeasure 1 s = gammaMeasure a r) :
        s = r := by
      have fit := (gammaMeasure_mean_variance_eq_iff ha hr (m := 1 / s) (v := 1 / s ^ 2)
        (by positivity) (by positivity)).1 ⟨by rw [← e, integral_id_gammaMeasure one_pos hs],
          by rw [← e, variance_id_gammaMeasure one_pos hs]⟩
      rw [fit.2]; field_simp
    have l := rate one_pos ha (h1.map_eq.symm.trans e1.map_eq)
    have u := rate (by norm_num : (0:ℝ) < 2) hb (h2.map_eq.symm.trans e2.map_eq); linarith

-- Constant summands belong to the point-mass alternative, not to a zero-shape gamma law.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    let X := fun _ : Ω ↦ (3 : ℝ)
    let Y := fun _ : Ω ↦ (2 : ℝ)
    IndepFun (X + Y) (fun ω ↦ X ω / (X ω + Y ω)) P := by
  intro X Y
  apply (indep_sum_share_iff (X := X) (Y := Y) measurable_const measurable_const
    (ae_of_all _ fun _ ↦ by norm_num [X]) (ae_of_all _ fun _ ↦ by norm_num [Y])
    (indepFun_const_left _ _)).2
  exact Or.inl ⟨3, by norm_num, 2, by norm_num,
    hasLaw_dirac_of_ae_eq .rfl, hasLaw_dirac_of_ae_eq .rfl⟩

-- The first tilted identity alone is not enough. Take two iid copies of a fair law on
-- {1,2}; symmetry gives the first identity at every t. The two displayed negative
-- arguments force incompatible values for the mixed-moment constant.
private abbrev fair := bernoulliMeasure true false (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)
private abbrev value (b : Bool) : ℝ := if b then 2 else 1
private abbrev sample := fair.prod fair

private lemma four (f : Bool × Bool → ℝ) : ∫ z, f z ∂sample =
    (f (true,true) + f (true,false) + f (false,true) + f (false,false)) / 4 := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [fair, integral_bernoulliMeasure, smul_eq_mul]; ring

example : (∀ t : ℝ, ∫ z, value z.1 * Real.exp (t * (value z.1 + value z.2)) ∂sample =
      (1/2) * ∫ z, (value z.1 + value z.2) * Real.exp (t * (value z.1 + value z.2)) ∂sample) ∧
    ¬ ∃ d : ℝ, ∀ t < 0, ∫ z, value z.1 * value z.2 * Real.exp (t * (value z.1 + value z.2)) ∂sample =
      d * ∫ z, (value z.1 + value z.2)^2 * Real.exp (t * (value z.1 + value z.2)) ∂sample := by
  constructor
  · intro t; rw [four, four]; norm_num [value]; ring
  · rintro ⟨d, hd⟩
    have u := hd (-Real.log 2) (neg_lt_zero.2 (Real.log_pos (by norm_num)))
    have v := hd (-Real.log 4) (neg_lt_zero.2 (Real.log_pos (by norm_num)))
    rw [four, four] at u v
    have e (a : ℝ) (ha : 0 < a) (n : ℕ) : Real.exp (-(Real.log a * n)) = (a ^ n)⁻¹ := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log ha]
    have e2 (a : ℝ) (ha : 0 < a) : Real.exp (-(Real.log a * 2)) = (a ^ 2)⁻¹ := e a ha 2
    have e3 (a : ℝ) (ha : 0 < a) : Real.exp (-(Real.log a * 3)) = (a ^ 3)⁻¹ := e a ha 3
    have e4 (a : ℝ) (ha : 0 < a) : Real.exp (-(Real.log a * 4)) = (a ^ 4)⁻¹ := e a ha 4
    norm_num [value, neg_mul] at u v
    simp only [e2 2 (by norm_num), e3 2 (by norm_num), e4 2 (by norm_num)] at u
    simp only [e2 4 (by norm_num), e3 4 (by norm_num), e4 4 (by norm_num)] at v
    norm_num at u v
    linarith

end MathlibExtTest.Probability.Lukacs
