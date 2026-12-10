/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CovariateShiftRisk
import Mathlib.Probability.StrongLaw

/-!
# Importance-weighted risk under covariate shift (tests)

A concrete one-dimensional instance: uniform source on `[0, 1]` against twice-uniform
target on `[0, 1/2]`, with target label law agreeing with the source label law almost
everywhere but not everywhere, and a quadratic-plus-label loss. Checks both branches of
the importance weight, the risk identity, and that the weights integrate to one.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CSLibExtTest.ComputerScience.CovariateShiftRisk

/-- Source support: the unit cube in dimension one. -/
def S : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0:ℝ) 1)

/-- Target support: the lower half of the unit cube. -/
noncomputable def T : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0:ℝ) (1/2))

/-- Source density: uniform on `S`. -/
noncomputable def pX : (Fin 1 → ℝ) → ℝ≥0 := S.indicator 1

/-- Target density: twice uniform on `T`. -/
noncomputable def qX : (Fin 1 → ℝ) → ℝ≥0 := fun x ↦ 2 * T.indicator 1 x

/-- Source law. -/
noncomputable def PX : Measure (Fin 1 → ℝ) := volume.withDensity fun x ↦ (pX x : ℝ≥0∞)

/-- Target law. -/
noncomputable def QX : Measure (Fin 1 → ℝ) := volume.withDensity fun x ↦ (qX x : ℝ≥0∞)

/-- Source label law: always label `0`. -/
noncomputable def κP : Kernel (Fin 1 → ℝ) (Fin 2) :=
  Kernel.deterministic (fun _ ↦ 0) measurable_const

/-- Alternative label law: always label `1`. -/
noncomputable def κ1 : Kernel (Fin 1 → ℝ) (Fin 2) :=
  Kernel.deterministic (fun _ ↦ 1) measurable_const

/-- The nonnegative half-line of features is measurable. -/
theorem hsm : MeasurableSet {x : Fin 1 → ℝ | 0 ≤ x 0} :=
  measurableSet_le measurable_const (measurable_pi_apply 0)

/-- Target label law: label `0` on the nonnegative half-line, label `1` elsewhere. It
agrees with `κP` almost everywhere under `QX` but not everywhere. -/
noncomputable def κQ : Kernel (Fin 1 → ℝ) (Fin 2) :=
  haveI : DecidablePred (· ∈ {x : Fin 1 → ℝ | 0 ≤ x 0}) := fun _ ↦ Classical.propDecidable _
  Kernel.piecewise hsm κP κ1

/-- The test predictor: the single feature. -/
def fs : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0

/-- The test loss: squared feature plus label. -/
def ℓs : (Fin 1 → ℝ) → Fin 2 → ℝ → ℝ := fun x y _ ↦ (x 0)^2 + (y.val : ℝ)

/-- `S` is measurable. -/
theorem hSm : MeasurableSet S :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc

/-- `T` is measurable. -/
theorem hTm : MeasurableSet T :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc

/-- The target support lies in the source support. -/
theorem hTS : T ⊆ S := by
  intro x hx
  simp only [S, T, Set.mem_pi, Set.mem_Icc] at hx ⊢
  intro i _
  exact ⟨(hx i (Set.mem_univ i)).1, le_trans (hx i (Set.mem_univ i)).2 (by norm_num)⟩

/-- The source density is measurable. -/
theorem hpXm : Measurable pX := by
  simp only [pX]
  exact measurable_one.indicator hSm

/-- The target density is measurable. -/
theorem hqXm : Measurable qX := by
  unfold qX
  exact measurable_const.mul (measurable_one.indicator hTm)

/-- The source support has volume one. -/
theorem hvolS : volume S = 1 := by
  simp only [S]
  rw [volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
  norm_num [ENNReal.ofReal_one]

/-- The target support has volume one half. -/
theorem hvolT : volume T = ENNReal.ofReal (1/2) := by
  simp only [T]
  rw [volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
  norm_num

/-- The source law is a probability measure. -/
instance : IsProbabilityMeasure PX := ⟨by
  simp only [PX, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcongr : (fun x : Fin 1 → ℝ ↦ ((pX x : ℝ≥0∞))) = S.indicator 1 := by
    funext x
    by_cases hx : x ∈ S
    · simp only [pX, Set.indicator_of_mem hx, Pi.one_apply]
      norm_cast
    · simp only [pX, Set.indicator_of_notMem hx]
      norm_cast
  rw [hcongr, lintegral_indicator_one hSm, hvolS]⟩

/-- The target law is a probability measure. -/
instance : IsProbabilityMeasure QX := ⟨by
  simp only [QX, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcongr : (fun x : Fin 1 → ℝ ↦ ((qX x : ℝ≥0∞)))
      = fun x ↦ 2 * T.indicator 1 x := by
    funext x
    by_cases hx : x ∈ T
    · simp only [qX, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      norm_cast
    · simp only [qX, Set.indicator_of_notMem hx, mul_zero]
      norm_cast
  rw [hcongr, lintegral_const_mul _ (measurable_one.indicator hTm),
    lintegral_indicator_one hTm, hvolT,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_cast, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num [ENNReal.ofReal_one]⟩

/-- The target density vanishes outside `T`. -/
theorem hqX_eq_zero_of_notMem {x : Fin 1 → ℝ} (hx : x ∉ T) : qX x = 0 := by
  simp [qX, Set.indicator_of_notMem hx]

/-- The target law is absolutely continuous with respect to the source law. -/
theorem hacT : QX ≪ PX := by
  refine LE.le.absolutelyContinuous_of_ae ?_
  intro p hp
  have hpE : Measurable (fun x : Fin 1 → ℝ ↦ (pX x : ℝ≥0∞)) := hpXm.coe_nnreal_ennreal
  have hqE : Measurable (fun x : Fin 1 → ℝ ↦ (qX x : ℝ≥0∞)) := hqXm.coe_nnreal_ennreal
  have hp' : ∀ᵐ x ∂PX, x ∈ p := hp
  have goal' : ∀ᵐ x ∂QX, x ∈ p := by
    simp only [PX, QX] at hp' ⊢
    rw [ae_withDensity_iff hpE] at hp'
    rw [ae_withDensity_iff hqE]
    filter_upwards [hp'] with x hx hqx
    have hqx0 : qX x ≠ 0 := fun h => hqx (ENNReal.coe_eq_zero.mpr h)
    have hxT : x ∈ T := by
      by_contra hmem
      exact hqx0 (hqX_eq_zero_of_notMem hmem)
    have hxS : x ∈ S := hTS hxT
    have hpx1 : pX x = 1 := by simp [pX, Set.indicator_of_mem hxS]
    have hne : (pX x : ℝ≥0∞) ≠ 0 := by
      rw [hpx1]
      norm_cast
    exact hx hne
  exact goal'

/-- The target law concentrates on `T`. -/
theorem hQT : ∀ᵐ x ∂QX, x ∈ T := by
  have hqE : Measurable (fun x : Fin 1 → ℝ ↦ (qX x : ℝ≥0∞)) := hqXm.coe_nnreal_ennreal
  simp only [QX]
  rw [ae_withDensity_iff hqE]
  filter_upwards with x hqx
  by_contra hmem
  exact hqx (ENNReal.coe_eq_zero.mpr (hqX_eq_zero_of_notMem hmem))

/-- The source label law is Markov. -/
instance : IsMarkovKernel κP := by
  unfold κP
  infer_instance

/-- The alternative label law is Markov. -/
instance : IsMarkovKernel κ1 := by
  unfold κ1
  infer_instance

/-- The target label law is Markov. -/
instance : IsMarkovKernel κQ := by
  change IsMarkovKernel (Kernel.piecewise hsm κP κ1)
  infer_instance

/-- The target label law by cases. -/
theorem κQ_apply (x : Fin 1 → ℝ) :
    κQ x = if x ∈ {x : Fin 1 → ℝ | 0 ≤ x 0} then κP x else κ1 x := by
  simp only [κQ]
  rw [Kernel.piecewise_apply]

/-- The label laws agree `QX`-almost everywhere. -/
theorem hcovT : κP =ᵐ[QX] κQ := by
  filter_upwards [hQT] with x hxT
  have hx0 : x 0 ∈ Set.Icc (0:ℝ) (1/2) := (Set.mem_pi.mp hxT) 0 (Set.mem_univ 0)
  have hxs : x ∈ {x : Fin 1 → ℝ | 0 ≤ x 0} := hx0.1
  simp [κQ_apply, hxs]

/-- The test predictor is measurable. -/
theorem hfs : Measurable fs := by
  unfold fs
  exact measurable_pi_apply 0

/-- The composed test loss is measurable. -/
theorem hLs : Measurable (fun z : (Fin 1 → ℝ) × Fin 2 ↦ ℓs z.1 z.2 (fs z.1)) := by
  have h1 : Measurable (fun z : (Fin 1 → ℝ) × Fin 2 ↦ (z.1 0)^2) :=
    ((measurable_pi_apply 0).comp measurable_fst).pow_const 2
  have h2 : Measurable (fun z : (Fin 1 → ℝ) × Fin 2 ↦ ((z.2.val : ℕ) : ℝ)) :=
    (Measurable.of_discrete (f := fun y : Fin 2 ↦ ((y.val : ℕ) : ℝ))).comp measurable_snd
  have heq : (fun z : (Fin 1 → ℝ) × Fin 2 ↦ ℓs z.1 z.2 (fs z.1))
      = fun z ↦ (z.1 0)^2 + ((z.2.val : ℕ) : ℝ) := by
    funext z
    simp only [ℓs]
  rw [heq]
  exact h1.add h2

/-- The test loss is nonnegative. -/
theorem hL0s : ∀ z : (Fin 1 → ℝ) × Fin 2, 0 ≤ ℓs z.1 z.2 (fs z.1) := by
  intro z
  simp only [ℓs]
  exact add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- The test loss is integrable under the target joint law. -/
theorem hLfs : Integrable (fun z : (Fin 1 → ℝ) × Fin 2 ↦ ℓs z.1 z.2 (fs z.1)) (QX ⊗ₘ κQ) := by
  have hQT' : ∀ᵐ z ∂(QX ⊗ₘ κQ), z.1 ∈ T :=
    Measure.ae_compProd_of_ae_fst κQ hTm hQT
  refine Integrable.of_bound hLs.aestronglyMeasurable 2 ?_
  filter_upwards [hQT'] with z hz
  have hx0 : z.1 0 ∈ Set.Icc (0:ℝ) (1/2) := (Set.mem_pi.mp hz) 0 (Set.mem_univ 0)
  have e1 : (z.1 0)^2 ≤ 1 := by
    calc (z.1 0)^2 ≤ (1/2)^2 := pow_le_pow_left₀ hx0.1 hx0.2 2
    _ = 1/4 := by norm_num
    _ ≤ 1 := by norm_num
  have e2 : ((z.2.val : ℕ) : ℝ) ≤ 1 := by
    have h := z.2.2
    norm_cast
    omega
  have hnn : 0 ≤ ℓs z.1 z.2 (fs z.1) := hL0s z
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simp only [ℓs]
  linarith

/-- On the target support, the importance weight equals two. -/
theorem weight_eq_two_on_T : ∀ x ∈ T, qX x / pX x = 2 := by
  intro x hxT
  have hxS : x ∈ S := hTS hxT
  simp [pX, qX, Set.indicator_of_mem hxT, Set.indicator_of_mem hxS]

/-- On the source support outside the target support, the importance weight vanishes
(`0 / 1 = 0`). -/
theorem weight_eq_zero_on_diff : ∀ x ∈ S, x ∉ T → qX x / pX x = 0 := by
  intro x hxS hxT
  simp [pX, qX, Set.indicator_of_mem hxS, Set.indicator_of_notMem hxT]

/-- Outside the source support, the importance weight vanishes (`0 / 0 = 0`). -/
theorem weight_eq_zero_outside_S : ∀ x ∉ S, qX x / pX x = 0 := by
  intro x hxS
  have hxT : x ∉ T := fun h => hxS (hTS h)
  simp [pX, qX, Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxS]

/-- The risk identity on the test instance. -/
theorem test_risk_identity :
    ∫ z, ℓs z.1 z.2 (fs z.1) ∂(QX ⊗ₘ κQ) =
      ∫ z, ((qX z.1 / pX z.1 : ℝ≥0) : ℝ) * ℓs z.1 z.2 (fs z.1) ∂(PX ⊗ₘ κP) :=
  Cslib.MachineLearning.Sampling.integral_loss_eq_integral_density_ratio_mul
    PX QX pX qX hpXm hqXm rfl rfl hacT κP κQ hcovT fs hfs ℓs hLs hL0s hLfs

/-- On the test instance, the importance weights integrate to one under the source joint
law. -/
theorem test_weights_integrate_to_one :
    ∫ z, ((qX z.1 / pX z.1 : ℝ≥0) : ℝ) ∂(PX ⊗ₘ κP) = 1 := by
  have h := Cslib.MachineLearning.Sampling.integral_loss_eq_integral_density_ratio_mul
    PX QX pX qX hpXm hqXm rfl rfl hacT κP κP Filter.EventuallyEq.rfl
    fs hfs (fun _ _ _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (integrable_const 1)
  simp only [mul_one] at h
  rw [integral_const, Measure.real_def, Measure.compProd_apply_univ, measure_univ,
    ENNReal.toReal_one, one_smul] at h
  exact h.symm

end CSLibExtTest.ComputerScience.CovariateShiftRisk
