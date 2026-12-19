/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.LayerwiseWassersteinBarycenters
public import Domains.Biology.SystemsBiology.SkeletalRootGhost
public import MathlibExt.MeasureTheory.OptimalTransport.DiracBarycenter
import Mathlib.Probability.Kernel.Disintegration.Unique
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Copula.Basic

/-! # Layerwise barycenters of parallel single-stem roots -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuadraticTransport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal NNReal ProbabilityTheory

namespace RootSystemMeasure

/-- The root law of one straight vertical stem at horizontal position `a`: uniform depth on
`[0,1]` times the horizontal point mass at `a`. Its depth marginal assigns zero mass to points.

Sources: single-limb model from Definitions 3.1–3.3 of Kim, Pass and Schneider,
https://doi.org/10.2140/paa.2020.2.581; this explicit family is derived here. -/
noncomputable def uniformStem {E : Type*} [MeasurableSpace E] (a : E) : AtomlessDepthLaw E :=
  ⟨(unitSlab 0).prod (Measure.dirac a).toProbabilityMeasure, by
    change NullSingletonClass (((unitSlab 0 : Measure ℝ).prod (Measure.dirac a)).fst)
    rw [Measure.fst_prod]
    change NullSingletonClass (volume.restrict (Icc (0 : ℝ) (0 + 1)))
    infer_instance⟩

private theorem stemDepth {E : Type*} [MeasurableSpace E] (a : E) :
    (uniformStem a).1.map Prod.fst = unitSlab 0 := ProbabilityMeasure.map_fst_prod _ _

private theorem layer_uniformStem {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (a : E) : ∀ᵐ l ∂volume.restrict (Icc (0 : ℝ) 1),
    horizontalLayer (uniformStem a) l = ⟨Measure.dirac a, inferInstance⟩ := by
  let η := unitSlab 0
  let U : Measure ℝ := volume.restrict (Icc 0 1)
  have hη : (η : Measure ℝ) = U := by simp [η, unitSlab, U]
  let ρ := (uniformStem a).1
  have hv : (ρ : Measure (ℝ × E)).fst = η := by
    change ((η : Measure ℝ).prod (Measure.dirac a)).fst = η
    exact Measure.fst_prod
  have : NullSingletonClass (η : Measure ℝ) := by rw [hη]; infer_instance
  have hc : Continuous (cdf (η : Measure ℝ)) := continuous_iff_continuousAt.mpr fun x ↦
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ x).mpr (measure_singleton x)
  have hr : depthRescale ρ = U ⊗ₘ Kernel.const ℝ (Measure.dirac a) := by
    change (ρ : Measure (ℝ × E)).map (fun z ↦ (cdf (ρ : Measure (ℝ × E)).fst z.1, z.2)) = _
    rw [hv, Measure.compProd_const]
    calc
      _ = ((η : Measure ℝ).map (cdf (η : Measure ℝ))).prod ((Measure.dirac a).map id) :=
        (Measure.map_prod_map _ _ (monotone_cdf _).measurable measurable_id).symm
      _ = _ := by rw [MathlibExt.Probability.map_cdf_eq_uniform _ hc, Measure.map_id]
  have : IsFiniteMeasure U := by dsimp [U]; infer_instance
  have hd : IsFiniteMeasure (depthRescale ρ) := by unfold depthRescale; infer_instance
  have hker : (depthRescale ρ).condKernel =ᵐ[U] Kernel.const ℝ (Measure.dirac a) := by
    have h := condKernel_compProd U (Kernel.const ℝ (Measure.dirac a))
    simpa only [← hr] using h
  filter_upwards [hker] with l hl
  exact Subtype.ext hl

private theorem measurableCostToStem {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E]
    (μ : AtomlessDepthLaw E) (a : E) : AEMeasurable
      (fun l ↦ transportCost 2 (horizontalLayer μ l) (horizontalLayer (uniformStem a) l))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (depthRescale μ.1) := by unfold depthRescale; infer_instance
  have hm : Measurable (fun x : E ↦ ENNReal.ofReal (dist a x ^ 2)) := by fun_prop
  refine (hm.lintegral_kernel (κ := (depthRescale μ.1).condKernel)).aemeasurable.congr ?_
  filter_upwards [layer_uniformStem a] with l hl
  rw [hl, transportCost_two_dirac_right]
  rfl

/-- For finitely many vertical single-stem roots with uniform depth on `[0,1]` and positions
`xᵢ` in a second-countable standard Borel real inner product space, take nonnegative weights
with sum one. The uniform vertical stem at their affine combination is a weak skeletal root
and is a layerwise-Wasserstein barycenter among **all** probability laws with atomless depth,
not just among straight stems. This asserts a minimizer, not uniqueness or general branching
preservation.

Sources: Kim, Pass and Schneider, Proposition 2.5 and Theorem 3.6,
https://doi.org/10.2140/paa.2020.2.581; this explicit parallel-stem case is derived here. -/
theorem uniformStem_barycenter {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] (w : ι → ℝ≥0) (x : ι → E) (hw : ∑ i, (w i : ℝ) = 1) :
    let b := Finset.univ.affineCombination ℝ x (fun i ↦ (w i : ℝ))
    IsWeakSkeletalRoot (uniformStem b).1 ∧ ∀ η : AtomlessDepthLaw E,
      ∑ i, (w i : ℝ≥0∞) * layerwiseCost (uniformStem b) (uniformStem (x i)) ≤
        ∑ i, (w i : ℝ≥0∞) * layerwiseCost η (uniformStem (x i)) := by
  let b := Finset.univ.affineCombination ℝ x (fun i ↦ (w i : ℝ))
  constructor
  · apply isWeakSkeletalRoot_of_singleLimb _ 1 (by norm_num) (fun _ ↦ b) 0
      (LipschitzWith.const b).lipschitzOnWith
    · change ((unitSlab 0 : Measure ℝ).prod (Measure.dirac b)).fst ≪ volume
      rw [Measure.fst_prod]
      exact Measure.restrict_le_self.absolutelyContinuous
    · change ∀ᵐ z ∂(unitSlab 0 : Measure ℝ).prod (Measure.dirac b), z.1 ∈ Icc 0 1 ∧ z.2 = b
      rw [Measure.prod_dirac]
      apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
        ((measurable_fst measurableSet_Icc).inter (measurable_snd (measurableSet_singleton b)))).2
      simpa [unitSlab] using
        (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc 0 1) measurableSet_Icc)
  · intro η
    apply layerwiseCost_sum_le_of_components w (fun i ↦ uniformStem (x i)) (uniformStem b) η
      (fun i ↦ measurableCostToStem _ _) (fun i ↦ measurableCostToStem _ _)
    · have h0 := wasserstein_self (by norm_num : (0 : ℝ) < 2) (unitSlab 0)
      have hz : transportCost 2 (unitSlab 0) (unitSlab 0) = 0 := by
        change transportCost 2 (unitSlab 0) (unitSlab 0) ^ (1 / 2 : ℝ) = 0 at h0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with h | h
        · exact h.1
        · linarith [h.2]
      simp only [stemDepth, hz, mul_zero, Finset.sum_const_zero, zero_le]
    · filter_upwards [layer_uniformStem b, ae_all_iff.mpr (fun i ↦ layer_uniformStem (x i))]
        with l hb hi
      simp only [hb, hi]
      exact dirac_affineCombination_minimizes w x hw (horizontalLayer η l)

end RootSystemMeasure
