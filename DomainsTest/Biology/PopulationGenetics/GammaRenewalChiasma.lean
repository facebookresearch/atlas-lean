/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.GammaRenewalChiasma
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

/-! # Tests for the gamma renewal model of chiasma placement

* Non-vacuity: for every shape `v ≥ 1`, the coordinates of a product space, with the equilibrium
  residual law of the gamma law for the first distance, the gamma law for the others, uniform
  chromatid choices and a uniform chromatid for the haploid product, satisfy
  `IsGammaChiasmaModel`.
* On that space: `2` chiasmata and `1` crossover per chromatid on average on a bivalent of
  `100` cM.
* Shape `4`: the distance between successive chiasmata has variance `1 / 16` and coefficient of
  variation `1 / 2`.
* Shape `1`: two loci `50` cM apart recombine with probability `(1 - e^{-1}) / 2`, between `0.31`
  and `0.32`, and the number of crossovers between them is `0` with probability `e^{-1/2}`.
* Conventions, on one sample point: with all distances `0.4`, the chiasmata lie at `0.4, 0.8, …`,
  so `2` lie in `[0, 1]`; when the chiasmata numbered `0, 2, …` involve sister chromatid `0` of
  each homolog and the others sister chromatid `1`, each chromatid has `1` crossover in `[0, 1]`,
  and in `[0, 0.5]` the sister chromatids `0` have `1` and the sister chromatids `1` none.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.PopulationGenetics.GammaRenewalChiasma

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.PopulationGenetics.GammaRenewalChiasma
open MathlibExt.Biology.PopulationGenetics.Linkage (haldane)
open scoped NNReal ENNReal

/-! ### Non-vacuity -/

/-- The laws of the distances in the model with shape `v`: the equilibrium residual law of the
gamma law of shape `v` and rate `2 v` for the distance from the left end to the first chiasma,
and that gamma law for the distances between successive chiasmata. -/
noncomputable def distLaw (v : ℝ) : ℕ → Measure ℝ
  | 0 => equilibriumResidualMeasure (gammaMeasure v (2 * v))
  | _ + 1 => gammaMeasure v (2 * v)

/-- The distance laws are probability laws for a positive shape. -/
theorem isProbabilityMeasure_distLaw {v : ℝ} (hv : 0 < v) (n : ℕ) :
    IsProbabilityMeasure (distLaw v n) := by
  have := isProbabilityMeasure_gammaMeasure hv (by positivity : 0 < 2 * v)
  cases n with
  | zero =>
    have hIio : gammaMeasure v (2 * v) (Iio 0) = 0 := by
      have h := ae_nonneg_gammaMeasure v (2 * v)
      rw [ae_iff] at h
      simp only [not_le] at h
      exact h
    have hint : Integrable (fun x : ℝ ↦ x) (gammaMeasure v (2 * v)) :=
      integrable_id_gammaMeasure hv (by positivity)
    have h0 : 0 ≤ᵐ[gammaMeasure v (2 * v)] fun x : ℝ ↦ x := by
      filter_upwards [ae_nonneg_gammaMeasure v (2 * v)] with x hx using hx
    have hm : ∫⁻ x, ENNReal.ofReal x ∂gammaMeasure v (2 * v) = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint h0,
        integral_id_gammaMeasure hv (by positivity)]
      congr 1
      field_simp
    exact ⟨equilibriumResidualMeasure_univ hIio (by rw [hm]; norm_num) (by rw [hm]; simp)⟩
  | succ n => exact this

/-- The sample space of the model: the distances, the chromatid choices and the chromatid of the
haploid product. -/
abbrev Sample : Type := ((ℕ → ℝ) × (ℕ → Fin 2 → Fin 2)) × (Fin 2 × Fin 2)

/-- The product law on the sample space, for a positive shape `v`: independent distances with the
laws `distLaw v`, independent uniform chromatid choices and an independent uniform chromatid for
the haploid product. -/
noncomputable def modelMeasure (v : ℝ) (hv : 0 < v) : Measure Sample :=
  haveI := isProbabilityMeasure_distLaw hv
  ((Measure.infinitePi (distLaw v)).prod
    (Measure.infinitePi fun _ : ℕ ↦ (uniformOn univ : Measure (Fin 2 → Fin 2)))).prod
    (uniformOn univ)

/-- The distances, as coordinates. -/
def dist (n : ℕ) (ω : Sample) : ℝ := ω.1.1 n

/-- The chromatid choices, as coordinates. -/
def choice (i : ℕ) (ω : Sample) : Fin 2 → Fin 2 := ω.1.2 i

/-- The chromatid of the haploid product, as a coordinate. -/
def product (ω : Sample) : Fin 2 × Fin 2 := ω.2

/-- **Non-vacuity.** For every shape `v ≥ 1`, the coordinates of the product space satisfy the
gamma renewal model of chiasma placement. -/
theorem isGammaChiasmaModel {v : ℝ} (hv : 1 ≤ v) :
    IsGammaChiasmaModel v dist choice product (modelMeasure v (by linarith)) := by
  have hv0 : 0 < v := by linarith
  have := isProbabilityMeasure_distLaw hv0
  set μT := Measure.infinitePi (distLaw v) with hμT
  set μC := Measure.infinitePi fun _ : ℕ ↦ (uniformOn univ : Measure (Fin 2 → Fin 2)) with hμC
  set μG := (uniformOn univ : Measure (Fin 2 × Fin 2)) with hμG
  have hP : modelMeasure v (by linarith) = (μT.prod μC).prod μG := rfl
  -- The blocks of coordinates have the product laws.
  have hpair : HasLaw (fun ω : Sample ↦ ω.1) (μT.prod μC) (modelMeasure v (by linarith)) := by
    rw [hP]
    exact measurePreserving_fst.hasLaw
  have hseqT : HasLaw (fun ω : Sample ↦ ω.1.1) μT (modelMeasure v (by linarith)) :=
    measurePreserving_fst.hasLaw.comp hpair
  have hseqC : HasLaw (fun ω : Sample ↦ ω.1.2) μC (modelMeasure v (by linarith)) :=
    measurePreserving_snd.hasLaw.comp hpair
  have hG : HasLaw product μG (modelMeasure v (by linarith)) := by
    rw [hP]
    exact measurePreserving_snd.hasLaw
  have hT (n : ℕ) : HasLaw (dist n) (distLaw v n) (modelMeasure v (by linarith)) :=
    (measurePreserving_eval_infinitePi (distLaw v) n).hasLaw.comp hseqT
  have hC (i : ℕ) : HasLaw (choice i) (uniformOn univ) (modelMeasure v (by linarith)) :=
    (measurePreserving_eval_infinitePi _ i).hasLaw.comp hseqC
  have : IsProbabilityMeasure (modelMeasure v (by linarith)) := hG.isProbabilityMeasure
  refine ⟨hv, hT 0, fun n ↦ hT (n + 1), ?_, fun i ↦ ?_, hC, ?_, hG, ?_, ?_⟩
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hT hseqT.aemeasurable).2 hseqT
  · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hC hseqC.aemeasurable).2 hseqC
  · exact (indepFun_iff_hasLaw_prodMk_prod hseqT hseqC).2 hpair
  · refine (indepFun_iff_hasLaw_prodMk_prod hpair hG).2 ?_
    rw [hP]
    exact HasLaw.id

/-! ### The calibration on a bivalent of `100` cM -/

/-- On a bivalent of `100` cM (`1` Morgan) there are `2` chiasmata on average. -/
example {v : ℝ} (hv : 1 ≤ v) :
    ∫⁻ ω, (PoissonProcess.count dist 1 ω : ℝ≥0∞) ∂modelMeasure v (by linarith) = 2 := by
  rw [((isGammaChiasmaModel hv).morgan_calibration 1 (0, 0)).1]
  simp

/-- On a bivalent of `100` cM there is `1` crossover on average on each chromatid. -/
example {v : ℝ} (hv : 1 ≤ v) (c : Fin 2 × Fin 2) :
    ∫⁻ ω, (crossoverCount dist choice c 1 ω : ℝ≥0∞) ∂modelMeasure v (by linarith) = 1 := by
  rw [((isGammaChiasmaModel hv).morgan_calibration 1 c).2.2.2.2]
  simp

/-- Each chromatid is involved in a given chiasma with probability `1 / 2`. -/
example {v : ℝ} (hv : 1 ≤ v) (c : Fin 2 × Fin 2) (i : ℕ) :
    modelMeasure v (by linarith) {ω | involves choice c i ω = true} = 2⁻¹ :=
  ((isGammaChiasmaModel hv).morgan_calibration 0 c).2.1 i

/-! ### Shape four -/

/-- At shape `4` the distance between successive chiasmata has variance `1 / 16`. -/
example (n : ℕ) : Var[dist (n + 1); modelMeasure 4 (by norm_num)] = 1 / 16 := by
  rw [((isGammaChiasmaModel (by norm_num : (1 : ℝ) ≤ 4)).interference_parameter n).2.1]
  norm_num

/-- At shape `4` the coefficient of variation is `1 / 2`, below its value `1` at shape `1`. -/
example (n : ℕ) :
    √(Var[dist (n + 1); modelMeasure 4 (by norm_num)]) /
      (modelMeasure 4 (by norm_num))[dist (n + 1)] = 1 / 2 := by
  rw [((isGammaChiasmaModel (by norm_num : (1 : ℝ) ≤ 4)).interference_parameter n).2.2.1,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Shape one -/

/-- At shape `1` the distances between successive chiasmata are exponential of rate `2`. -/
example (n : ℕ) : HasLaw (dist (n + 1)) (expMeasure 2) (modelMeasure 1 one_pos) :=
  ((isGammaChiasmaModel le_rfl).interference_parameter n).2.2.2.1 rfl

/-- At shape `1` two loci `50` cM (`1 / 2` Morgan) apart recombine with probability
`(1 - e^{-1}) / 2`. -/
example (x : ℝ≥0) :
    (modelMeasure 1 one_pos).real {ω | Odd (crossoverCount dist choice (product ω) (x + 1 / 2) ω -
      crossoverCount dist choice (product ω) x ω)} = (1 - Real.exp (-1)) / 2 := by
  rw [((isGammaChiasmaModel le_rfl).haldane_of_shape_one).2.2.2 x (1 / 2), haldane]
  norm_num

/-- `(1 - e^{-1}) / 2` lies between `0.31` and `0.32`. -/
example : 0.31 < (1 - Real.exp (-1)) / 2 ∧ (1 - Real.exp (-1)) / 2 < 0.32 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv₁ : (Real.exp 1)⁻¹ < 0.38 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]
    norm_num at h1 ⊢
    linarith
  have hinv₂ : 0.36 < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]
    norm_num at h2 ⊢
    linarith
  rw [Real.exp_neg]
  constructor <;> linarith

/-- At shape `1` there is no crossover between two loci `50` cM apart on a given chromatid with
probability `e^{-1/2}`. -/
example (c : Fin 2 × Fin 2) (x : ℝ≥0) :
    (modelMeasure 1 one_pos).real {ω | crossoverCount dist choice c (x + 1 / 2) ω -
      crossoverCount dist choice c x ω = 0} = Real.exp (-(1 / 2)) := by
  have hlaw := ((isGammaChiasmaModel le_rfl).haldane_of_shape_one).2.2.1 c x (1 / 2)
  rw [hlaw.measureReal_eq (p := fun k ↦ k = 0) MeasurableSet.of_discrete,
    show {k : ℕ | k = 0} = {0} from rfl, measureReal_def, poissonMeasure_singleton,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-! ### Conventions on one sample point -/

/-- Distances all `0.4` Morgan: the chiasma numbered `i` lies at `0.4 (i + 1)`. -/
noncomputable def sampleDist (_ : ℕ) (_ : Unit) : ℝ := 2 / 5

/-- The chiasmata numbered `0, 2, …` involve sister chromatid `0` of each homolog, the others
sister chromatid `1`. -/
def sampleChoice (i : ℕ) (_ : Unit) : Fin 2 → Fin 2 := fun _ ↦ if Even i then 0 else 1

-- The arrival times of the sample point.
private lemma arrivalTime_sampleDist (k : ℕ) :
    PoissonProcess.arrivalTime sampleDist k () = k * (2 / 5) := by
  simp [PoissonProcess.arrivalTime, sampleDist]

/-- Two chiasmata, at `0.4` and `0.8`, lie in `[0, 1]`. -/
theorem count_sample_one : PoissonProcess.count sampleDist 1 () = 2 := by
  refine PoissonProcess.count_of_gap _ _ _ (fun _ ↦ by norm_num [sampleDist]) 2 ?_
  simp only [arrivalTime_sampleDist]
  norm_num

/-- One chiasma, at `0.4`, lies in `[0, 0.5]`. -/
theorem count_sample_half : PoissonProcess.count sampleDist (1 / 2) () = 1 := by
  refine PoissonProcess.count_of_gap _ _ _ (fun _ ↦ by norm_num [sampleDist]) 1 ?_
  simp only [arrivalTime_sampleDist]
  norm_num

/-- Sister chromatid `0` of homolog `0` has one crossover in `[0, 1]`, at the chiasma numbered
`0`. -/
example : crossoverCount sampleDist sampleChoice (0, 0) 1 () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_one]
  decide

/-- Sister chromatid `1` of homolog `1` has one crossover in `[0, 1]`, at the chiasma numbered
`1`. -/
example : crossoverCount sampleDist sampleChoice (1, 1) 1 () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_one]
  decide

/-- Sister chromatid `1` of homolog `0` has one crossover in `[0, 1]`, at the chiasma numbered
`1`. -/
example : crossoverCount sampleDist sampleChoice (0, 1) 1 () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_one]
  decide

/-- Sister chromatid `0` of homolog `1` has one crossover in `[0, 1]`, at the chiasma numbered
`0`. -/
example : crossoverCount sampleDist sampleChoice (1, 0) 1 () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_one]
  decide

/-- In `[0, 0.5]`, sister chromatid `0` of homolog `0` has one crossover. -/
example : crossoverCount sampleDist sampleChoice (0, 0) (1 / 2) () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_half]
  decide

/-- In `[0, 0.5]`, sister chromatid `0` of homolog `1` has one crossover. -/
example : crossoverCount sampleDist sampleChoice (1, 0) (1 / 2) () = 1 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_half]
  decide

/-- In `[0, 0.5]`, sister chromatid `1` of homolog `0` has no crossover. -/
example : crossoverCount sampleDist sampleChoice (0, 1) (1 / 2) () = 0 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_half]
  decide

/-- In `[0, 0.5]`, sister chromatid `1` of homolog `1` has no crossover. -/
example : crossoverCount sampleDist sampleChoice (1, 1) (1 / 2) () = 0 := by
  simp only [crossoverCount, PoissonProcess.thinning, count_sample_half]
  decide

end DomainsTest.Biology.PopulationGenetics.GammaRenewalChiasma
