/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MutantWaveCloneSize
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the mutant waves of an exponentially growing tumour

Concrete values of the rates, constants, point counts, LePage points, mutation times, clone
sizes, wave populations and σ-fields of
`Domains.Biology.CancerGenomics.MutantWaveCloneSize`, with positive and negative examples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

namespace DomainsTest.Biology.CancerGenomics.MutantWaveCloneSize

open Domains.Biology.CancerGenomics.MutantWaveCloneSize
open Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-! ### Rates and constants

`R₁` has `a_k = k + 1`, `b_k = 0`, `u_k = 4`, so `λ_k = k + 1`, `α_1 = 1/2`, `α_2 = 2/3`. -/

private noncomputable def R₁ : Rates := ⟨fun k => (k : ℝ) + 1, fun _ => 0, fun _ => 4⟩

example : R₁.growth 1 = 2 := by norm_num [Rates.growth, R₁]

example : R₁.growth 1 ≠ 1 := by norm_num [Rates.growth, R₁]

example : R₁.index 1 = 1 / 2 := by norm_num [Rates.index, Rates.growth, R₁]

example : R₁.index 2 = 2 / 3 := by norm_num [Rates.index, Rates.growth, R₁]

example : R₁.index 1 ≠ 1 := by norm_num [Rates.index, Rates.growth, R₁]

/-- At `k = 0` the index is `λ_0 / λ_0 = 1`. -/
example : R₁.index 0 = 1 := by norm_num [Rates.index, Rates.growth, R₁]

private theorem R₁_index_one : R₁.index 1 = 1 / 2 := by norm_num [Rates.index, Rates.growth, R₁]

private theorem R₁_cMu_one : R₁.cMu 1 = √Real.pi / 2 := by
  rw [Rates.cMu, R₁_index_one, Real.Gamma_one_half_eq]
  norm_num [Rates.growth, R₁]
  ring

example : R₁.cMu 1 = √Real.pi / 2 := R₁_cMu_one

example : R₁.cMu 1 ≠ 0 := by
  rw [R₁_cMu_one]
  have := Real.sqrt_pos.2 Real.pi_pos
  positivity

private theorem R₁_cH_one : R₁.cH 1 = Real.pi / 2 := by
  rw [Rates.cH, R₁_cMu_one, R₁_index_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq]
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt Real.pi_pos.le]

example : R₁.cH 1 = Real.pi / 2 := R₁_cH_one

example : R₁.cH 1 ≠ 1 := by
  rw [R₁_cH_one]
  linarith [Real.pi_gt_three]

example : R₁.cTheta 0 = 1 := by norm_num [Rates.cTheta, Rates.growth, R₁]

private theorem R₁_cTheta_zero : R₁.cTheta 0 = 1 := by norm_num [Rates.cTheta, Rates.growth, R₁]

private theorem R₁_cTheta_one : R₁.cTheta 1 = Real.pi / 2 := by
  have h0 : R₁.growth 0 / R₁.growth 0 = 1 := by norm_num [Rates.growth, R₁]
  change R₁.cTheta 0 * R₁.cH 1 ^ (R₁.growth 0 / R₁.growth 0) = _
  rw [R₁_cTheta_zero, h0, Real.rpow_one, R₁_cH_one, one_mul]

example : R₁.cTheta 1 = Real.pi / 2 := R₁_cTheta_one

example : R₁.cTheta 1 ≠ R₁.cTheta 0 := by
  rw [R₁_cTheta_one, R₁_cTheta_zero]
  linarith [Real.pi_gt_three]

private theorem R₁_muProd_two : R₁.muProd 2 = 8 := by
  have h0 : R₁.growth 0 / R₁.growth 0 = 1 := by norm_num [Rates.growth, R₁]
  have h1 : R₁.growth 0 / R₁.growth 1 = 1 / 2 := by norm_num [Rates.growth, R₁]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change 1 * R₁.mutation 1 ^ (R₁.growth 0 / R₁.growth 0) *
    R₁.mutation 2 ^ (R₁.growth 0 / R₁.growth 1) = 8
  rw [h0, h1, Real.rpow_one, show R₁.mutation 2 = 4 from rfl, h4,
    show R₁.mutation 1 = 4 from rfl]
  norm_num

example : R₁.muProd 2 = 8 := R₁_muProd_two

example : R₁.muProd 2 ≠ 16 := by rw [R₁_muProd_two]; norm_num

example : R₁.muProd 0 = 1 := rfl

example : R₁.Valid where
  death_nonneg _ := by simp [R₁]
  growth_pos k := by simp only [Rates.growth, R₁, sub_zero]; positivity
  growth_strictMono := by
    intro i j hij
    simp only [Rates.growth, R₁, sub_zero]
    exact_mod_cast Nat.add_lt_add_right hij 1
  mutation_pos _ _ := by norm_num [R₁]

/-- Constant growth rates are not strictly increasing. -/
example : ¬ (⟨fun _ => 2, fun _ => 1, fun _ => 1⟩ : Rates).Valid := by
  intro h
  have := h.growth_strictMono (show 0 < 1 by norm_num)
  simp [Rates.growth] at this

/-! ### Power-law Poisson points -/

/-- With `C = 1`, `α = 1` and `X i = 1 / (i + 1)`, the transformed points are `i + 1`, so
`t` of them are at most `t`. -/
theorem pointCount_example (t : ℕ) :
    pointCount (fun _ : Unit => (1 : ℝ)) 1 (fun i _ => 1 / ((i : ℝ) + 1)) (t : ℝ≥0) () = t := by
  unfold pointCount
  have hset : {i : ℕ | (1 : ℝ) * (1 / ((i : ℝ) + 1)) ^ (-1 : ℝ) ≤ ((t : ℝ≥0) : ℝ)} = Iio t := by
    ext i
    simp only [mem_ofPred_eq, mem_Iio, one_mul, Real.rpow_neg_one, one_div, inv_inv,
      NNReal.coe_natCast]
    constructor
    · intro h
      have : (i : ℝ) < t := by linarith
      exact_mod_cast this
    · intro h
      have : (i : ℝ) + 1 ≤ t := by exact_mod_cast h
      exact this
  rw [hset, ncard_Iio_nat]

example : pointCount (fun _ : Unit => (1 : ℝ)) 1 (fun i _ => 1 / ((i : ℝ) + 1)) 2 () = 2 := by
  simpa using pointCount_example 2

example : pointCount (fun _ : Unit => (1 : ℝ)) 1 (fun i _ => 1 / ((i : ℝ) + 1)) 2 () ≠ 3 := by
  have := pointCount_example 2
  simp only [Nat.cast_ofNat] at this
  rw [this]
  norm_num

/-- With unit interarrival times the LePage points of scale `1` and index `1` are `1 / (i + 1)`. -/
example (i : ℕ) : lepagePoints 1 1 (fun _ (_ : Unit) => (1 : ℝ)) i () = 1 / ((i : ℝ) + 1) := by
  simp [lepagePoints, PoissonProcess.arrivalTime]

example : lepagePoints 1 1 (fun _ (_ : Unit) => (1 : ℝ)) 0 () ≠ 2 := by
  norm_num [lepagePoints, PoissonProcess.arrivalTime]

/-- The coordinates of the product of rate-one exponential laws give power-law Poisson points. -/
private theorem lepage_isPowerLawPoissonPoints : IsPowerLawPoissonPoints (fun _ => (2 : ℝ)) (1 / 2)
    (lepagePoints 2 (1 / 2) fun j (x : ℕ → ℝ) => x j)
    (haveI := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
     Measure.infinitePi fun _ : ℕ => expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  refine isPowerLawPoissonPoints_lepagePoints (by norm_num) (by norm_num) (fun i => ?_) ?_
  · exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).map_eq⟩
  · exact iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

example : IsPowerLawPoissonPoints (fun _ => (2 : ℝ)) (1 / 2)
    (lepagePoints 2 (1 / 2) fun j (x : ℕ → ℝ) => x j)
    (haveI := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
     Measure.infinitePi fun _ : ℕ => expMeasure 1) :=
  lepage_isPowerLawPoissonPoints

/-- For index `1/2` the ratio of the sum of the points to the largest point has mean 2. -/
example : (haveI := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
    ∫ x, (∑' i, lepagePoints 2 (1 / 2) (fun j (x : ℕ → ℝ) => x j) i x) /
      lepagePoints 2 (1 / 2) (fun j (x : ℕ → ℝ) => x j) 0 x ∂Measure.infinitePi
        fun _ : ℕ => expMeasure 1) = 2 := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  rw [integral_sum_div_max (by norm_num) (by norm_num) (by norm_num)
    lepage_isPowerLawPoissonPoints]
  norm_num

/-- Constant points are not listed in strictly decreasing order. -/
example : ¬ IsPowerLawPoissonPoints (fun _ : Unit => (1 : ℝ)) 1 (fun _ _ => (1 : ℝ))
    (Measure.dirac ()) := by
  intro h
  obtain ⟨ω, hω⟩ := h.ae_strictAnti.exists
  exact lt_irrefl _ (hω (show 0 < 1 by norm_num))

/-! ### The wave system -/

example : IsProbabilityMeasure (waveLaw (Measure.dirac (1 : ℝ))) := inferInstance

/-- Under `waveLaw (dirac 1)` the initial size is `1`. -/
theorem waveLaw_fst (a : ℝ) :
    waveLaw (Measure.dirac (1 : ℝ)) {ω | ω.1 = a} = Measure.dirac (1 : ℝ) {a} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : {ω : WaveSample | ω.1 = a} = {a} ×ˢ univ := by ext ω; simp
  rw [this, waveLaw, Measure.prod_prod, measure_univ, mul_one]

example : waveLaw (Measure.dirac (1 : ℝ)) {ω | ω.1 = 1} = 1 := by
  rw [waveLaw_fst]; simp

example : waveLaw (Measure.dirac (1 : ℝ)) {ω | ω.1 = 0} = 0 := by
  rw [waveLaw_fst]; simp

/-- Under `waveLaw ν` the first interarrival time `e (1, 0)` of the type-1 clock is at most `1`
with probability `1 - e^{-1}`, its value under the rate-one exponential law. -/
theorem waveLaw_clock_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    waveLaw ν {ω | ω.2.1 (1, 0) ≤ 1} = ENNReal.ofReal (1 - Real.exp (-1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hset : {ω : WaveSample | ω.2.1 (1, 0) ≤ 1} =
      univ ×ˢ ({e : ℕ × ℕ → ℝ | e (1, 0) ≤ 1} ×ˢ univ) := by
    ext ω
    simp
  have hA : (Measure.infinitePi fun _ : ℕ × ℕ => expMeasure 1) {e | e (1, 0) ≤ 1} =
      expMeasure 1 (Iic 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => expMeasure 1) (1, 0)).measure_preimage
      measurableSet_Iic.nullMeasurableSet
  rw [hset, waveLaw, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul, mul_one]
  rw [hA, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  norm_num

/-- The clock probability is not the value `1 - e^{-2}` of the rate-two exponential law. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    waveLaw ν {ω | ω.2.1 (1, 0) ≤ 1} ≠ ENNReal.ofReal (1 - Real.exp (-2)) := by
  rw [waveLaw_clock_le_one]
  intro h
  have h1 := Real.exp_le_exp.2 (show (-1 : ℝ) ≤ 0 by norm_num)
  have h2 := Real.exp_lt_exp.2 (show (-2 : ℝ) < -1 by norm_num)
  rw [Real.exp_zero] at h1
  rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h
  linarith

/-- Under the pressure `∫_{-∞}^t e^s ds = e^t` a positive clock value `γ` is reached at
`log γ`. -/
theorem mutationTime_exp {γ : ℝ} (hγ : 0 < γ) :
    mutationTime 1 Real.exp γ = Real.log γ := by
  unfold mutationTime
  have : {t : ℝ | γ ≤ 1 * ∫ s in Iic t, Real.exp s} = Ici (Real.log γ) := by
    ext t
    simp only [mem_ofPred_eq, one_mul, integral_exp_Iic, mem_Ici]
    exact (Real.log_le_iff_le_exp hγ).symm
  rw [this, csInf_Ici]

example : mutationTime 1 Real.exp 2 = Real.log 2 := mutationTime_exp (by norm_num)

example : mutationTime 1 Real.exp 2 ≠ 0 := by
  rw [mutationTime_exp (by norm_num)]
  exact (Real.log_pos (by norm_num)).ne'

/-- A nonpositive clock value is reached at every time; the set of times is not bounded below
and `sInf` gives `0`. -/
example : mutationTime 1 Real.exp (-1) = 0 := by
  unfold mutationTime
  have : {t : ℝ | (-1 : ℝ) ≤ 1 * ∫ s in Iic t, Real.exp s} = univ := by
    ext t
    simp only [mem_ofPred_eq, one_mul, integral_exp_Iic, mem_univ, iff_true]
    linarith [Real.exp_pos t]
  rw [this]
  exact Real.sInf_of_not_bddBelow not_bddBelow_univ

/-- A noise whose cells live `ln 2 / (b + d)` and then die. -/
private noncomputable def dyingNoise : Noise :=
  fun _ => (⟨1 / 2, by norm_num, by norm_num⟩, 1, 0)

/-- `R₀` has `a_k = k + 1`, `b_k = 0` and `u_k = 1`: `λ_k = k + 1`. -/
private noncomputable def R₀ : Rates := ⟨fun k => (k : ℝ) + 1, fun _ => 0, fun _ => 1⟩

private theorem popSize_dyingNoise :
    popSize 1 (R₀.birth 1) (R₀.death 1) 0 dyingNoise = 1 := by
  unfold popSize
  have hlife : 0 < lifetime (R₀.birth 1) (R₀.death 1) dyingNoise (0, []) := by
    simp only [lifetime, dyingNoise, R₀]
    have := Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    norm_num
    linarith
  have hset : {c | IsAlive 1 (R₀.birth 1) (R₀.death 1) dyingNoise 0 c} = {((0 : ℕ), [])} := by
    ext ⟨i, p⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hb, -⟩, -⟩
      cases p with
      | nil => exact ⟨by simpa [IsBorn] using hb, rfl⟩
      | cons x p =>
        exfalso
        have hd := hb.2
        simp [Divides, dyingNoise, R₀] at hd
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by simp [IsBorn], by simp [birthTime]⟩, by simpa [birthTime] using hlife⟩
  rw [hset, ncard_singleton]

example : waveCloneSize R₀ 1 0 dyingNoise 0 = 1 := by
  simp [waveCloneSize, popSize_dyingNoise]

example (ξ : Noise) : waveCloneSize R₀ 1 1 ξ 0 = 0 := by
  simp [waveCloneSize]

example (e : ℕ × ℕ → ℝ) (ξ : ℕ × ℕ → Noise) : pop R₀ 0 0 (3, e, ξ) = 3 := by
  simp [pop]

example (e : ℕ × ℕ → ℝ) (ξ : ℕ × ℕ → Noise) : pop R₀ 0 0 (3, e, ξ) ≠ 0 := by
  simp [pop]

/-- The sample with `V_0 = 1`, unit interarrival times and dying cells. -/
private noncomputable def ω₀ : WaveSample := (1, fun _ => 1, fun _ => dyingNoise)

/-- In `ω₀` the type-1 pressure is `∫_{-∞}^t e^s ds = e^t`, so the clock value `n + 1` is
reached at `log (n + 1)`. -/
private theorem mutTime_ω₀ (n : ℕ) : mutTime R₀ 1 n ω₀ = Real.log ((n : ℝ) + 1) := by
  have hγ : PoissonProcess.arrivalTime (fun j (ω' : WaveSample) => ω'.2.1 (1, j)) (n + 1) ω₀ =
      (n : ℝ) + 1 := by
    simp [PoissonProcess.arrivalTime, ω₀]
  have hpop : (fun s => pop R₀ (1 - 1) s ω₀) = Real.exp := by
    funext s
    simp [pop, ω₀, Rates.growth, R₀]
  unfold mutTime mutationTime
  rw [hγ, hpop, show R₀.mutation 1 = 1 from rfl]
  have hset : {t : ℝ | (n : ℝ) + 1 ≤ 1 * ∫ s in Iic t, Real.exp s} =
      Ici (Real.log ((n : ℝ) + 1)) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, one_mul, integral_exp_Iic]
    exact (Real.log_le_iff_le_exp (by positivity)).symm
  rw [hset, csInf_Ici]

example : mutTime R₀ 1 0 ω₀ = 0 := by
  rw [mutTime_ω₀]; norm_num

example : mutTime R₀ 1 1 ω₀ ≠ 0 := by
  rw [mutTime_ω₀]
  exact (Real.log_pos (by norm_num)).ne'

/-- Before the first mutation the type-1 population is empty. -/
example : pop R₀ 1 (-1) ω₀ = 0 := by
  rw [pop_succ]
  have : ∀ n, waveCloneSize R₀ (0 + 1) (mutTime R₀ (0 + 1) n ω₀) (ω₀.2.2 (0 + 1, n)) (-1) =
      0 := by
    intro n
    have h : (-1 : ℝ) < mutTime R₀ (0 + 1) n ω₀ := by
      rw [mutTime_ω₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
      linarith
    simp [waveCloneSize, not_le.2 h]
  simp [this]

/-- At the first mutation time the type-1 population is its one founder cell. -/
example : pop R₀ 1 0 ω₀ = 1 := by
  rw [pop_succ, tsum_eq_single 0]
  · have h0 : mutTime R₀ (0 + 1) 0 ω₀ = 0 := by
      rw [mutTime_ω₀]; norm_num
    simp only [waveCloneSize, h0, le_refl, ite_true, sub_self, zero_add]
    rw [show ω₀.2.2 (1, 0) = dyingNoise from rfl, popSize_dyingNoise, Nat.cast_one]
  · intro n hn
    have hlt : (0 : ℝ) < mutTime R₀ (0 + 1) n ω₀ := by
      rw [mutTime_ω₀]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      exact Real.log_pos (by linarith)
    simp [waveCloneSize, not_le.2 hlt]

example (j k : ℕ) (hj : j ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[wavesSigma R₀ k] (pop R₀ j t) := by
  refine Measurable.of_comap_le ?_
  exact le_iSup₂_of_le j hj (le_iSup₂_of_le t ht le_rfl)

/-- The first interarrival time of the type-1 clock is not determined by the type-0 wave. -/
example : ¬ MeasurableSet[wavesSigma R₀ 0] {ω : WaveSample | ω.2.1 (1, 0) ≤ 0} := by
  intro h
  have hle : wavesSigma R₀ 0 ≤ MeasurableSpace.comap Prod.fst inferInstance := by
    refine iSup₂_le fun j hj => iSup₂_le fun t _ => ?_
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    have : pop R₀ 0 t = (fun v : ℝ => v * Real.exp (R₀.growth 0 * t)) ∘ Prod.fst := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.mul_const _).comap_le
  obtain ⟨s, -, hs⟩ := (MeasurableSpace.measurableSet_comap).1 (hle _ h)
  have h0 : ((0 : ℝ), (fun _ => (0 : ℝ)), fun _ => dyingNoise) ∈
      {ω : WaveSample | ω.2.1 (1, 0) ≤ 0} := by simp
  have h1 : ((0 : ℝ), (fun _ => (1 : ℝ)), fun _ => dyingNoise) ∉
      {ω : WaveSample | ω.2.1 (1, 0) ≤ 0} := by simp
  rw [← hs] at h0 h1
  exact h1 h0

end DomainsTest.Biology.CancerGenomics.MutantWaveCloneSize
