/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoiselessGaussianDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Regression tests for label and observation laws and their pointwise conventions. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace MathlibExt.Probability.NoiselessGaussianDensity

open SubsphereRegression (Signal Rows rowLabels)

-- A Dirac signal has exactly one possible whole label vector, not independent label coordinates.
example {d m : ℕ} (s : Space d) (A : Rows m d) :
    labelLaw (Measure.dirac s) A id = Measure.dirac (rowLabels A s) := by
  unfold labelLaw
  exact Measure.map_dirac s

-- Closed cubes contain their boundary, unlike a strict-distance convention.
example : (fun _ : Fin 1 => (1 : ℝ)) ∈ closedLabelCube (fun _ => 0) 1 := by
  intro _
  simp

-- With zero rows, all labelled tuples satisfy every coordinate inequality vacuously.
example (y : Labels 0) : closedLabelCube y (-1) = Set.univ := by
  ext z
  exact ⟨fun _ => trivial, fun _ i => i.elim0⟩

-- The original joint law, rather than merely its signal or message marginal, survives extension.
example {d m n : ℕ} (μ : Measure ((Signal d × Bool) × Rows m d)) :
    (freshExtension μ n).fst = μ := freshExtension_fst μ n

-- Concatenation places the fresh rows after, not before, the old ones.
example {d m n : ℕ} (p : Experiment d m Bool × Rows n d) (i : Fin n) :
    (joinRows p).2 (Fin.natAdd m i) = p.2 i := by
  simp [joinRows]

-- The existing information API accepts the appended law without reassociating the sample.
example {d m : ℕ} (μ : Measure ((Signal d × Bool) × Rows m d)) (n : ℕ)
    [IsFiniteMeasure (appendRows μ n)] :
    ∃ r : ℝ≥0∞, r = SubsphereRegression.exposedInformation (appendRows μ n) := ⟨_, rfl⟩

-- The first coordinate conditions on the actual rows together with the message.
example {d m : ℕ} (μ : Measure (Experiment d m Bool))
    [IsFiniteMeasure (observationLaw μ)] :
    ∃ K : Kernel (Rows m d × Bool) (Labels m), K = (observationLaw μ).condKernel := ⟨_, rfl⟩

example {d m : ℕ} (s : Signal d) (msg : Bool) (A : Rows m d) (i : Fin m) :
    (observe ((s, msg), A)).1 = (A, msg) ∧ (observe ((s, msg), A)).2 i = ⟪A i, s.val⟫ :=
  ⟨rfl, rfl⟩

-- The row `A` occurs only with the true message, even though the signal is deterministic.
example {d m : ℕ} (s : Signal d) (A B : Rows m d) (hAB : A ≠ B) :
    observationLaw (Measure.dirac ((s, true), A) + Measure.dirac ((s, false), B))
      {x | x.1.1 = A ∧ x.1.2 = false} = 0 := by
  let U : Set ((Rows m d × Bool) × Labels m) := {x | x.1.1 = A ∧ x.1.2 = false}
  have hU : MeasurableSet U :=
    ((measurableSet_singleton A).preimage measurable_fst.fst).inter
      ((measurableSet_singleton false).preimage (measurable_snd.comp measurable_fst))
  have hpre := measurable_observe hU
  have h₁ : ((s, true), A) ∉ observe ⁻¹' U := by simp [U, observe]
  have h₂ : ((s, false), B) ∉ observe ⁻¹' U := by simp [U, observe, hAB.symm]
  change observationLaw _ U = 0
  rw [observationLaw, Measure.map_apply measurable_observe hU, add_apply,
    Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hpre, Set.indicator_of_notMem h₁,
    Set.indicator_of_notMem h₂, zero_add]

-- For one label, the closed cube around a Dirac atom has mass one at every positive radius.
private theorem cubeAverage_at_atom {d : ℕ} (s : Signal d) (A : Rows 1 d)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    cubeAverage (Measure.dirac s) A (rowLabels A s.val) δ = ENNReal.ofReal (2 * δ)⁻¹ := by
  let U := closedLabelCube (rowLabels A s.val) δ
  have hU : MeasurableSet U := measurableSet_closedLabelCube _ _
  have hm : Measurable (fun t : Signal d => rowLabels A t.val) :=
    SubsphereRegression.measurable_rowLabels.comp (measurable_const.prodMk measurable_subtype_coe)
  have hs : s ∈ (fun t : Signal d => rowLabels A t.val) ⁻¹' U := by
    change ∀ i, |rowLabels A s.val i - rowLabels A s.val i| ≤ δ
    intro i
    simpa using hδ
  change ENNReal.ofReal ((2 * δ)⁻¹ ^ 1) * labelLaw (Measure.dirac s) A Subtype.val U = _
  rw [labelLaw_apply _ _ measurable_subtype_coe hU, Measure.dirac_apply' _ (hm hU),
    Set.indicator_of_mem hs, pow_one]
  change ENNReal.ofReal (2 * δ)⁻¹ * 1 = _
  exact mul_one _

private theorem no_real_limit_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h₁ := (tendsto_atTop.1 hf) (L + 1)
  have h₂ := hL.eventually (gt_mem_nhds (lt_add_one L))
  obtain ⟨n, hn₁, hn₂⟩ := (h₁.and h₂).exists
  exact (not_lt_of_ge hn₁) hn₂

-- The real cube averages grow like `j / 2`; the real-limit convention returns zero.
example {d : ℕ} (s : Signal d) (A : Rows 1 d) :
    exactCubeDensity (Measure.dirac s) A (rowLabels A s.val) = 0 := by
  have hf : Tendsto (fun j : ℕ => (cubeAverage (Measure.dirac s) A (rowLabels A s.val)
      (1 / (j : ℝ))).toReal) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_div_const (show 0 < (2 : ℝ) by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    rw [cubeAverage_at_atom s A (by positivity), ENNReal.toReal_ofReal (by positivity)]
    field_simp
  unfold exactCubeDensity
  rw [realLimitOrZero_of_not_tendsto (no_real_limit_of_tendsto_atTop hf), ENNReal.ofReal_zero]

private noncomputable def oneCoordinate : Space 1 ≃ₗᵢ[ℝ] ℝ where
  __ := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private theorem volume_one_closedBall (δ : ℝ) :
    volume (Metric.closedBall (0 : Space 1) δ) = ENNReal.ofReal (2 * δ) := by
  have h := oneCoordinate.isometry.preimage_closedBall (0 : Space 1) δ
  simpa using calc
    volume (Metric.closedBall (0 : Space 1) δ) =
        volume (oneCoordinate ⁻¹' Metric.closedBall (oneCoordinate 0) δ) := congrArg volume h.symm
    _ = volume (Metric.closedBall (oneCoordinate 0) δ) := by
      rw [← Measure.map_apply oneCoordinate.continuous.measurable measurableSet_closedBall,
        oneCoordinate.measurePreserving.map_eq]
    _ = ENNReal.ofReal (2 * δ) := Real.volume_closedBall _ _

private theorem ballAverage_at_atom {d : ℕ} (A : Rows 1 d) (s : Space d) {δ : ℝ}
    (hδ : 0 < δ) :
    ballAverage (Measure.dirac s) A (rowMap A s) δ = ENNReal.ofReal (2 * δ)⁻¹ := by
  rw [ballAverage, Measure.map_dirac s, volume_one_closedBall]
  rw [Measure.dirac_apply' _ measurableSet_closedBall,
    Set.indicator_of_mem (Metric.mem_closedBall_self hδ.le)]
  change (1 : ℝ≥0∞) / ENNReal.ofReal (2 * δ) = _
  rw [one_div]
  exact (ENNReal.ofReal_inv_of_pos (by positivity)).symm

-- The Dirac label law gives infinite lower-ball density, not the cube fallback.
example {d : ℕ} (A : Rows 1 d) (s : Space d) :
    lowerBallDensity (Measure.dirac s) A (rowMap A s) = ∞ := by
  have hg : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / 2) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith)
      (tendsto_natCast_atTop_atTop.atTop_div_const (show 0 < (2 : ℝ) by norm_num))
  have ht : Tendsto (fun j : ℕ => ballAverage (Measure.dirac s) A (rowMap A s)
      (1 / ((j : ℝ) + 1))) atTop (𝓝 ∞) := by
    refine (ENNReal.tendsto_ofReal_nhds_top.mpr hg).congr' (Eventually.of_forall fun j => ?_)
    change ENNReal.ofReal (((j : ℝ) + 1) / 2) =
      ballAverage (Measure.dirac s) A (rowMap A s) (1 / ((j : ℝ) + 1))
    have hj : 0 < (j : ℝ) + 1 := by positivity
    rw [ballAverage_at_atom A s (one_div_pos.mpr hj)]
    congr 1
    field_simp
  exact ht.liminf_eq

private theorem gaussian_at_atom {d : ℕ} (A : Rows 1 d) (s : Space d) {δ : ℝ}
    (hδ : 0 < δ) :
    gaussianRegularization (Measure.dirac s) A (rowLabels A s) δ =
      1 / (Real.sqrt (2 * Real.pi) * δ) := by
  rw [gaussianRegularization, integral_dirac, Fin.prod_univ_one, sub_self]
  let variance : NNReal := ⟨δ ^ 2, sq_nonneg δ⟩
  change gaussianPDFReal 0 variance 0 = _
  have hpdf := congrFun (gaussianPDFReal_def 0 variance) (0 : ℝ)
  have hv : (variance : ℝ) = δ ^ 2 := rfl
  have hs : 0 ≤ 2 * Real.pi := by positivity
  rw [hpdf, hv, Real.sqrt_mul hs, Real.sqrt_sq hδ.le]
  simp [one_div]

-- Gaussian smoothing at the atom diverges too; its real-limit convention returns zero.
example {d : ℕ} (A : Rows 1 d) (s : Space d) :
    pointwiseGaussianDensity (Measure.dirac s) A (rowLabels A s) = 0 := by
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hf : Tendsto (fun j : ℕ => gaussianRegularization (Measure.dirac s) A (rowLabels A s)
      (1 / (j : ℝ))) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_div_const hπ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    rw [gaussian_at_atom A s (by positivity)]
    field_simp
  exact realLimitOrZero_of_not_tendsto (no_real_limit_of_tendsto_atTop hf)

-- A zero input law also gives no mass to balls or to the Gaussian-smoothed observations.
example {d m : ℕ} (A : Rows m d) (y : Space m) (δ : ℝ) :
    ballAverage (0 : Measure (Space d)) A y δ = 0 := by
  simp [ballAverage]

example {d m : ℕ} (A : Rows m d) (y : Labels m) (δ : ℝ) :
    gaussianRegularization (0 : Measure (Space d)) A y δ = 0 := by
  simp [gaussianRegularization]

-- The totalized real limit is not an arbitrary default on a convergent constant sequence.
example (x : ℝ) : realLimitOrZero (fun _ => x) = x := realLimitOrZero_of_tendsto tendsto_const_nhds

end MathlibExt.Probability.NoiselessGaussianDensity
