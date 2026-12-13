/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PoissonTechniqueMaximum
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-! # Tests for `Domains.Economics.PoissonTechniqueMaximum.poissonTechniqueMaximum_cdf`

With a Poisson count of mean `2` and samples constantly equal to `3`, the running maximum
is `0` when `N = 0` and `3` otherwise. Below the threshold (`q = 1`) the event is exactly
`{N = 0}` with probability `exp (-2)`; at (`q = 3`) and above (`q = 5`) the threshold the
probability is `1`, matching direct computations of the Poisson singleton and the event
sets. A corollary gives probability `1` for every `q ≥ 3`.

A second, nondegenerate instance takes the two-point law `ν = 2⁻¹ • (dirac 0 + dirac 1)`
on `ℝ≥0` and the product space `ℕ × (ℕ → ℝ≥0)`, where the count `N` is the first
projection and the samples `X k` are the coordinate evaluations on the second factor, an
infinite product of copies of `ν`. At `q = 0` the distribution function is `G 0 = 1/2`,
so the theorem gives probability `exp (-1)`.

## Main results

* `DomainsTest.Economics.PoissonTechniqueMaximum.iIndepFun_const_three`: the constant
  family is mutually independent (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.hasLaw_const_three`: each constant sample
  has law `dirac 3` (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.G_one_eq_zero`: the distribution function
  vanishes below the threshold (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.G_eq_one_of_ge`: the distribution function
  equals `1` at and above the threshold (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.poissonMax_cdf_const_three`: the theorem
  specialized to the Poisson(2) count and constant-`3` samples (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.ν_twoPoint`: the two-point law on `ℝ≥0`
  (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.isProbability_ν_twoPoint`: the two-point
  law is a probability measure (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.hasLaw_fst_twoPoint`: the first projection
  has the Poisson law (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.hasLaw_snd_twoPoint`: the second projection
  has the infinite product law (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.hasLaw_eval_twoPoint`: each coordinate
  sample has the two-point law (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.iIndepFun_twoPoint`: the coordinate samples
  are mutually independent (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.indepFun_fst_snd_twoPoint`: the count is
  independent of the sample sequence (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.G_zero_eq_half_twoPoint`: the distribution
  function at `0` is `1/2` (private helper).
* `DomainsTest.Economics.PoissonTechniqueMaximum.poissonMax_cdf_twoPoint`: the theorem
  specialized to the Poisson(2) count and two-point samples (private helper).
-/

namespace DomainsTest.Economics.PoissonTechniqueMaximum

open MeasureTheory ProbabilityTheory
open Domains.Economics.PoissonTechniqueMaximum
open scoped NNReal ENNReal

/-- The constant family `X k ω = 3` is mutually independent under `poissonMeasure 2`. -/
private theorem iIndepFun_const_three :
    iIndepFun (fun (_ : ℕ) (_ : ℕ) => (3:ℝ≥0)) (poissonMeasure 2) := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro S sets _
  change (poissonMeasure 2) (⋂ i ∈ S, (fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i)
    = ∏ i ∈ S, (poissonMeasure 2) ((fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i)
  by_cases hall : ∀ i ∈ S, (3:ℝ≥0) ∈ sets i
  · have hinter : ⋂ i ∈ S, (fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i = Set.univ := by
      simp only [Set.eq_univ_iff_forall, Set.mem_iInter, Set.mem_preimage]
      exact fun ω i hi => hall i hi
    have hfactor : ∀ i ∈ S, (poissonMeasure 2) ((fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i) = 1 := by
      intro i hi
      have hpre : (fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i = Set.univ :=
        Set.eq_univ_of_forall fun ω => hall i hi
      rw [hpre, measure_univ]
    rw [hinter, Finset.prod_congr rfl hfactor, measure_univ]
    simp
  · push Not at hall
    obtain ⟨i, hiS, hi⟩ := hall
    have hempty : (fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro ω hω
      exact hi hω
    have hinter : ⋂ j ∈ S, (fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets j = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro ω hω
      simp only [Set.mem_iInter] at hω
      have hωi := hω i hiS
      rw [hempty] at hωi
      exact hωi
    rw [hinter, measure_empty]
    refine Eq.symm (Finset.prod_eq_zero hiS ?_)
    change (poissonMeasure 2) ((fun _ : ℕ => (3:ℝ≥0)) ⁻¹' sets i) = 0
    rw [hempty, measure_empty]

/-- Each constant sample has law `dirac 3`. -/
private theorem hasLaw_const_three :
    HasLaw (fun _ : ℕ => (3:ℝ≥0)) (Measure.dirac (3:ℝ≥0)) (poissonMeasure 2) :=
  hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ => rfl)

/-- Below the threshold value the distribution function is `0`: `G 1 = 0`. -/
private theorem G_one_eq_zero :
    cdf ((Measure.dirac (3:ℝ≥0)).map (fun x : ℝ≥0 => (x:ℝ))) 1 = 0 := by
  rw [cdf_eq_real, Measure.real_def]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_apply]
  have hmem : ((3:ℝ≥0):ℝ) ∉ Set.Iic (1:ℝ) := by
    rw [Set.mem_Iic]
    norm_num
  rw [Set.indicator_of_notMem hmem _]
  simp

/-- At and above the threshold value the distribution function is `1`. -/
private theorem G_eq_one_of_ge {q : ℝ} (hq : (3:ℝ) ≤ q) :
    cdf ((Measure.dirac (3:ℝ≥0)).map (fun x : ℝ≥0 => (x:ℝ))) q = 1 := by
  rw [cdf_eq_real, Measure.real_def]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_apply]
  have hmem : ((3:ℝ≥0):ℝ) ∈ Set.Iic q := by
    rw [Set.mem_Iic]
    calc ((3:ℝ≥0):ℝ) = 3 := by norm_num
      _ ≤ q := hq
  rw [Set.indicator_of_mem hmem _, Pi.one_apply, ENNReal.toReal_one]

/-- `Domains.Economics.PoissonTechniqueMaximum.poissonTechniqueMaximum_cdf` for a
Poisson count of mean `2` and samples constantly equal to `3`. -/
private theorem poissonMax_cdf_const_three :
    let Xstar : ℕ → ℝ≥0 := fun n => (Finset.range n).sup (fun _ => (3:ℝ≥0))
    ∀ q : ℝ, 0 ≤ q → (poissonMeasure 2).real {n | (Xstar n : ℝ) ≤ q} =
      Real.exp (-(((2:ℝ≥0)):ℝ) * (1 - cdf ((Measure.dirac (3:ℝ≥0)).map
        (fun x : ℝ≥0 => (x:ℝ))) q)) := by
  exact poissonTechniqueMaximum_cdf (poissonMeasure 2) (2:ℝ≥0) (by norm_num) (fun n => n)
    (fun (_ : ℕ) (_ : ℕ) => (3:ℝ≥0)) (Measure.dirac (3:ℝ≥0))
    (fun q : ℝ => cdf ((Measure.dirac (3:ℝ≥0)).map (fun x : ℝ≥0 => (x:ℝ))) q)
    HasLaw.fun_id (fun _ => hasLaw_const_three) (fun q => rfl)
    iIndepFun_const_three (indepFun_const_right (fun n : ℕ => n) (fun _ : ℕ => (3:ℝ≥0)))

/-- (a) Below the threshold (`q = 1`): the maximum is below `1` exactly when `N = 0`, so the
probability is `exp (-2)`. -/
example : (poissonMeasure 2).real
    {n : ℕ | ((((Finset.range n).sup (fun _ => (3:ℝ≥0))) : ℝ≥0):ℝ) ≤ 1}
    = Real.exp (-2) := by
  have h := poissonMax_cdf_const_three 1 (by norm_num)
  rw [G_one_eq_zero] at h
  have hexp : -(((2:ℝ≥0)):ℝ) * (1 - 0) = (-2 : ℝ) := by norm_num
  rw [hexp] at h
  exact h

/-- (b) Direct computation: below the threshold the event is exactly `{N = 0}`. -/
example : (poissonMeasure 2).real
    {n : ℕ | ((((Finset.range n).sup (fun _ => (3:ℝ≥0))) : ℝ≥0):ℝ) ≤ 1}
    = (poissonMeasure 2).real {0} := by
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    have hne : (Finset.range n).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
    rw [Finset.sup_const hne] at h
    norm_num at h
  · intro h
    subst h
    rw [Finset.range_zero, Finset.sup_empty]
    change ((0:ℝ≥0):ℝ) ≤ (1:ℝ)
    norm_num

/-- (c) The Poisson(2) probability of `{0}` is `exp (-2)`, matching (a) and (b). -/
example : (poissonMeasure 2).real {0} = Real.exp (-2) := by
  rw [poissonMeasure_real_singleton]
  simp

/-- (d) At the threshold (`q = 3`): the maximum never exceeds `3`, so the probability is `1`. -/
example : (poissonMeasure 2).real
    {n : ℕ | ((((Finset.range n).sup (fun _ => (3:ℝ≥0))) : ℝ≥0):ℝ) ≤ 3}
    = 1 := by
  have h := poissonMax_cdf_const_three 3 (by norm_num)
  rw [G_eq_one_of_ge (by norm_num : (3:ℝ) ≤ 3)] at h
  have hexp : -(((2:ℝ≥0)):ℝ) * (1 - 1) = (0 : ℝ) := by norm_num
  rw [hexp, Real.exp_zero] at h
  exact h

/-- (e) Above the threshold (`q = 5`): the probability is `1`. -/
example : (poissonMeasure 2).real
    {n : ℕ | ((((Finset.range n).sup (fun _ => (3:ℝ≥0))) : ℝ≥0):ℝ) ≤ 5}
    = 1 := by
  have h := poissonMax_cdf_const_three 5 (by norm_num)
  rw [G_eq_one_of_ge (by norm_num : (3:ℝ) ≤ 5)] at h
  have hexp : -(((2:ℝ≥0)):ℝ) * (1 - 1) = (0 : ℝ) := by norm_num
  rw [hexp, Real.exp_zero] at h
  exact h

/-- (f) Corollary: above the threshold the maximum is always below `q`. -/
example (q : ℝ) (hq : (3:ℝ) ≤ q) : (poissonMeasure 2).real
    {n : ℕ | ((((Finset.range n).sup (fun _ => (3:ℝ≥0))) : ℝ≥0):ℝ) ≤ q}
    = 1 := by
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq
  have h := poissonMax_cdf_const_three q hq0
  rw [G_eq_one_of_ge hq] at h
  have hexp : -(((2:ℝ≥0)):ℝ) * (1 - 1) = (0 : ℝ) := by norm_num
  rw [hexp, Real.exp_zero] at h
  exact h

/-- The two-point law `ν = 2⁻¹ • (dirac 0 + dirac 1)` on `ℝ≥0`. -/
private noncomputable def ν_twoPoint : Measure ℝ≥0 :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0:ℝ≥0) + Measure.dirac (1:ℝ≥0))

/-- The two-point law is a probability measure. -/
private theorem isProbability_ν_twoPoint : IsProbabilityMeasure ν_twoPoint where
  measure_univ := by
    have hd0 : Measure.dirac (0:ℝ≥0) (Set.univ : Set ℝ≥0) = 1 := by
      rw [Measure.dirac_apply, Set.indicator_of_mem (Set.mem_univ _) _, Pi.one_apply]
    have hd1 : Measure.dirac (1:ℝ≥0) (Set.univ : Set ℝ≥0) = 1 := by
      rw [Measure.dirac_apply, Set.indicator_of_mem (Set.mem_univ _) _, Pi.one_apply]
    simp only [ν_twoPoint, smul_apply, add_apply, hd0, hd1, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.ofNat_ne_top

/-- The first projection has the Poisson law of mean `2`. -/
private theorem hasLaw_fst_twoPoint :
    HasLaw Prod.fst (poissonMeasure 2)
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))) := by
  have := isProbability_ν_twoPoint
  exact measurePreserving_fst.hasLaw

/-- The second projection has the infinite product law. -/
private theorem hasLaw_snd_twoPoint :
    HasLaw Prod.snd (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))) := by
  have := isProbability_ν_twoPoint
  exact measurePreserving_snd.hasLaw

/-- Each coordinate sample has the two-point law. -/
private theorem hasLaw_eval_twoPoint (k : ℕ) :
    HasLaw (fun ω : ℕ × (ℕ → ℝ≥0) => ω.2 k) ν_twoPoint
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))) := by
  have := isProbability_ν_twoPoint
  exact (measurePreserving_eval_infinitePi _ k).fun_comp_hasLaw hasLaw_snd_twoPoint

/-- The coordinate samples are mutually independent. -/
private theorem iIndepFun_twoPoint :
    iIndepFun (fun (k : ℕ) (ω : ℕ × (ℕ → ℝ≥0)) => ω.2 k)
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))) := by
  have := isProbability_ν_twoPoint
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi hasLaw_eval_twoPoint ?hm).mpr ?_
  · exact measurable_snd.aemeasurable
  · exact hasLaw_snd_twoPoint

/-- The count is independent of the whole sample sequence. -/
private theorem indepFun_fst_snd_twoPoint :
    IndepFun Prod.fst (fun (ω : ℕ × (ℕ → ℝ≥0)) (k : ℕ) => ω.2 k)
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))) := by
  have := isProbability_ν_twoPoint
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- At `q = 0` the distribution function of the two-point law is `1/2`. -/
private theorem G_zero_eq_half_twoPoint :
    cdf (ν_twoPoint.map (fun x : ℝ≥0 => (x:ℝ))) 0 = 1 / 2 := by
  have := isProbability_ν_twoPoint
  rw [cdf_eq_real, Measure.real_def]
  have hmap : (ν_twoPoint.map fun x : ℝ≥0 => (x:ℝ)) (Set.Iic 0)
      = ν_twoPoint {(0:ℝ≥0)} := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : (x:ℝ) = 0 := le_antisymm h (by positivity)
      exact NNReal.coe_eq_zero.mp h'
    · rintro rfl
      simp
  have hν : ν_twoPoint {(0:ℝ≥0)} = (2:ℝ≥0∞)⁻¹ := by simp [ν_twoPoint]
  rw [hmap, hν, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- `Domains.Economics.PoissonTechniqueMaximum.poissonTechniqueMaximum_cdf` for a
Poisson count of mean `2` and two-point samples on `ℝ≥0`. -/
private theorem poissonMax_cdf_twoPoint :
    let Xstar : ℕ × (ℕ → ℝ≥0) → ℝ≥0 :=
      fun ω => (Finset.range ω.1).sup (fun k => ω.2 k)
    ∀ q : ℝ, 0 ≤ q →
      ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))).real
        {ω | (Xstar ω : ℝ) ≤ q} =
      Real.exp (-(((2:ℝ≥0)):ℝ) * (1 - cdf (ν_twoPoint.map
        (fun x : ℝ≥0 => (x:ℝ))) q)) := by
  have := isProbability_ν_twoPoint
  exact poissonTechniqueMaximum_cdf
    ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint)))
    (2:ℝ≥0) (by norm_num) Prod.fst
    (fun (k : ℕ) (ω : ℕ × (ℕ → ℝ≥0)) => ω.2 k) ν_twoPoint
    (fun q : ℝ => cdf (ν_twoPoint.map (fun x : ℝ≥0 => (x:ℝ))) q)
    hasLaw_fst_twoPoint hasLaw_eval_twoPoint (fun q => rfl)
    iIndepFun_twoPoint indepFun_fst_snd_twoPoint

/-- (g) Nondegenerate two-point samples (`q = 0`): the distribution function is `1/2`,
so the probability is `exp (-1)`. -/
example : ((poissonMeasure 2).prod (Measure.infinitePi (fun _ : ℕ => ν_twoPoint))).real
    {ω : ℕ × (ℕ → ℝ≥0) | ((((Finset.range ω.1).sup (fun k => ω.2 k)) : ℝ≥0):ℝ) ≤ 0}
    = Real.exp (-1) := by
  have h := poissonMax_cdf_twoPoint 0 (by norm_num)
  rw [G_zero_eq_half_twoPoint] at h
  have hexp : -(((2:ℝ≥0)):ℝ) * (1 - 1/2) = (-1:ℝ) := by norm_num
  rw [hexp] at h
  exact h

end DomainsTest.Economics.PoissonTechniqueMaximum
