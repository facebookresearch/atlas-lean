/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import MathlibExt.MeasureTheory.OptimalTransport.InfiniteSlabEnergy
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.Quantile

/-! # Depth rescaling of root-system measures

We put depth first so that Mathlib's conditional kernel gives horizontal layers. Real-valued
depth includes laws supported on the nonnegative half-line, where the cdf is the mass from
zero through the given depth. The results do not require that support restriction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace RootSystemMeasure

/-- Given a probability measure on depth and horizontal position, push it forward by
`(y, x) ↦ (F(y), x)`, where `F` is the cumulative distribution function of its depth marginal.

Sources: Kim, Pass and Schneider, *Optimal transport and barycenters for dendritic measures*,
Definition 2.1, https://doi.org/10.2140/paa.2020.2.581. -/
noncomputable def depthRescale {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure (ℝ × X)) : Measure (ℝ × X) :=
  (μ : Measure (ℝ × X)).map fun p ↦ (cdf (μ : Measure (ℝ × X)).fst p.1, p.2)

private theorem fst_depthRescale {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure (ℝ × X)) :
    (depthRescale μ).fst = (μ : Measure (ℝ × X)).fst.map (cdf (μ : Measure (ℝ × X)).fst) := by
  let F := cdf (μ : Measure (ℝ × X)).fst
  have hF : Measurable F := F.mono.measurable
  have hfst : Measurable (Prod.fst : ℝ × X → ℝ) := measurable_fst
  have hcomp : Measurable (fun z : ℝ × X ↦ F z.1) := hF.comp hfst
  calc
    _ = (μ : Measure (ℝ × X)).map (fun z ↦ F z.1) :=
      Measure.fst_map_prodMk (μ := (μ : Measure (ℝ × X))) hcomp measurable_snd
    _ = _ := (Measure.map_map hF hfst).symm

/-- A probability measure on real depth and a nonempty standard Borel horizontal space with
atomless depth marginal admits horizontal probability layers after CDF rescaling: the rescaled
joint law is the composition-product of uniform Lebesgue levels and a Markov kernel.

Sources: Kim, Pass and Schneider, *Optimal transport and barycenters for dendritic measures*,
Definitions 2.1–2.2, https://doi.org/10.2140/paa.2020.2.581. The atomless case is derived here. -/
theorem exists_horizontalLayers {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (μ : ProbabilityMeasure (ℝ × X)) [NullSingletonClass (μ : Measure (ℝ × X)).fst] :
    ∃ κ : Kernel ℝ X, IsMarkovKernel κ ∧
      (volume.restrict (Icc (0 : ℝ) 1)) ⊗ₘ κ = depthRescale μ := by
  have : IsFiniteMeasure (depthRescale μ) := by unfold depthRescale; infer_instance
  refine ⟨(depthRescale μ).condKernel, inferInstance, ?_⟩
  have hc : Continuous (cdf (μ : Measure (ℝ × X)).fst) := continuous_iff_continuousAt.mpr fun x ↦
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ x).mpr (measure_singleton x)
  have h := Measure.disintegrate (depthRescale μ) (depthRescale μ).condKernel
  rwa [fst_depthRescale, MathlibExt.Probability.map_cdf_eq_uniform _ hc] at h

/-- The joint point mass at depth zero and horizontal position zero has rescaled depth law
`δ₁`, not Lebesgue measure on `[0,1]`. It cannot be disintegrated into probability layers
against Lebesgue levels.

Sources: counterexample derived here to the unrestricted reading of Definitions 2.1–2.2 of
Kim, Pass and Schneider, https://doi.org/10.2140/paa.2020.2.581. -/
theorem depthRescale_dirac_zero :
    let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (0, 0), inferInstance⟩
    (depthRescale μ).fst = Measure.dirac 1 ∧
      ¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
        (volume.restrict (Icc (0 : ℝ) 1)) ⊗ₘ κ = depthRescale μ := by
  dsimp only
  let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (0, 0), inferInstance⟩
  have hμ : (μ : Measure (ℝ × ℝ)).fst = Measure.dirac 0 := by
    simp [μ, Measure.fst, Measure.map_dirac' measurable_fst]
  have hF : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by simp [cdf_eq_real, measureReal_def]
  have h : (depthRescale μ).fst = Measure.dirac 1 := by
    rw [fst_depthRescale, hμ, Measure.map_dirac' (monotone_cdf _).measurable, hF]
  refine ⟨h, ?_⟩
  rintro ⟨κ, hκ, hk⟩
  have bad := congrArg Measure.fst hk
  rw [Measure.fst_compProd, h] at bad
  have e := congrArg (fun ρ : Measure ℝ ↦ ρ ({1} : Set ℝ)) bad
  simp at e

open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (transportCost)

/-- Probability laws on real depth and horizontal position whose depth marginal assigns zero
mass to each singleton. Real depths permit arbitrary origins, including the nonnegative depths
of root systems. No condition is imposed on atoms of the horizontal marginal.

Sources: Kim, Pass and Schneider, Definitions 2.1–2.2, https://doi.org/10.2140/paa.2020.2.581;
the domain restriction for deterministic rescaling is made explicit here. -/
abbrev AtomlessDepthLaw (X : Type*) [MeasurableSpace X] :=
  {μ : ProbabilityMeasure (ℝ × X) // NullSingletonClass (μ : Measure (ℝ × X)).fst}

/-- For a law with atomless real depth and nonempty standard Borel horizontal space, its
horizontal layer at rank `l` is the probability given by the conditional kernel of the
vertically rescaled measure. This choice is canonical only almost everywhere in the rank.

Sources: Kim, Pass and Schneider, Definition 2.2, https://doi.org/10.2140/paa.2020.2.581. -/
noncomputable def horizontalLayer {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (μ : AtomlessDepthLaw X) (l : ℝ) : ProbabilityMeasure X := by
  have : IsFiniteMeasure (depthRescale μ.1) := by unfold depthRescale; infer_instance
  exact ((depthRescale μ.1).condKernel l).toProbabilityMeasure

/-- For two probability laws with atomless real depth and nonempty standard Borel horizontal
space equipped with a pseudo-extended metric, the squared layerwise transport cost is the
quadratic depth transport cost plus the integral of the quadratic horizontal transport costs
against Lebesgue measure on the unit interval. The value may be infinite. The measurable space
on `X` need not come from the pseudo-metric. Without measurability, `∫⁻` in the rank integral
and in the coupling costs denotes the lower integral: the supremum of the integrals of measurable
simple functions bounded above by the integrand. For measurable integrands these are the usual
nonnegative Lebesgue integrals.

Sources: Kim, Pass and Schneider, Definition 2.2, equation (2-1),
https://doi.org/10.2140/paa.2020.2.581; the extended-valued version is used here. -/
noncomputable def layerwiseCost {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (μ ν : AtomlessDepthLaw X) : ℝ≥0∞ :=
  transportCost 2 (μ.1.map Prod.fst) (ν.1.map Prod.fst) +
    ∫⁻ l in Icc (0 : ℝ) 1, transportCost 2 (horizontalLayer μ l) (horizontalLayer ν l)

/-- Lebesgue probability on the unit rectangle with depth interval `[a,a+1]` and horizontal
interval `[0,1]`. The first coordinate is depth. Each measure has compact support and is
absolutely continuous with respect to planar Lebesgue measure.

Sources: explicit example derived here for Corollary 2.6 of Kim, Pass and Schneider,
https://doi.org/10.2140/paa.2020.2.581. -/
noncomputable def unitRectangle (a : ℝ) : AtomlessDepthLaw ℝ :=
  ⟨(QuadraticTransport.unitSlab a).prod (QuadraticTransport.unitSlab 0), by
    rw [ProbabilityMeasure.toMeasure_prod, Measure.fst_prod]
    change NullSingletonClass (volume.restrict (Icc a (a + 1)))
    infer_instance⟩

/-- For the uniform unit rectangles whose lower depth endpoints are the positive integers, the
weights `1/(k(k+1))` sum to one, but every candidate joint probability with atomless depth has
infinite layerwise Fréchet energy. This already holds for its depth term, regardless of its
horizontal layers or of whether the candidate has finite second moment.

Sources: counterexample derived here to omitting a finite expected cost hypothesis in
Kim, Pass and Schneider, Corollary 2.6, https://doi.org/10.2140/paa.2020.2.581. -/
theorem unitRectangle_layerwiseEnergy_eq_top (μ : AtomlessDepthLaw ℝ) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * (n + 2))) 1 ∧
      (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * (n + 2))) *
        layerwiseCost μ (unitRectangle (n + 1))) = ∞ := by
  refine ⟨?_, ?_⟩
  · have hw := Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum.hasSum_one_div_mul_add_one
      (j := 1) le_rfl
    have shift (n : ℕ) : 1 / ((1 + (n : ℝ)) * (1 + n + 1)) =
        1 / (((n : ℝ) + 1) * (n + 2)) := by ring
    simpa only [Nat.cast_one, div_one, shift] using hw
  apply top_unique
  rw [← QuadraticTransport.unitSlab_energy_eq_top (μ.1.map Prod.fst)]
  apply tsum_le_tsum
  intro n
  have hdepth (a : ℝ) : (unitRectangle a).1.map Prod.fst = QuadraticTransport.unitSlab a :=
    ProbabilityMeasure.map_fst_prod _ _
  change _ * transportCost 2 _ _ ≤ _ * layerwiseCost μ (unitRectangle ((n : ℝ) + 1))
  rw [layerwiseCost, hdepth]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le

/-- For finitely many input probability laws of atomless real depth on a nonempty standard
Borel pseudo-extended metric horizontal space, compare two candidates. Suppose the first has
no larger weighted quadratic transport cost in depth and, at almost every uniform rank, no
larger weighted quadratic horizontal cost. For finite nonnegative weights and almost-everywhere
measurable horizontal cost functions for both candidates, its weighted layerwise cost is no larger.
In particular minimizers of the component costs minimize the total cost.

Sources: Kim, Pass and Schneider, Proposition 2.5 (sufficiency, finite input family),
https://doi.org/10.2140/paa.2020.2.581. -/
theorem layerwiseCost_sum_le_of_components {X ι : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [Fintype ι] (w : ι → ℝ≥0) (ν : ι → AtomlessDepthLaw X)
    (μ η : AtomlessDepthLaw X)
    (hm : ∀ i, AEMeasurable
      (fun l ↦ transportCost 2 (horizontalLayer μ l) (horizontalLayer (ν i) l))
      (volume.restrict (Icc (0 : ℝ) 1)))
    (he : ∀ i, AEMeasurable
      (fun l ↦ transportCost 2 (horizontalLayer η l) (horizontalLayer (ν i) l))
      (volume.restrict (Icc (0 : ℝ) 1)))
    (hd : ∑ i, (w i : ℝ≥0∞) * transportCost 2 (μ.1.map Prod.fst) ((ν i).1.map Prod.fst) ≤
      ∑ i, (w i : ℝ≥0∞) * transportCost 2 (η.1.map Prod.fst) ((ν i).1.map Prod.fst))
    (hl : ∀ᵐ l ∂volume.restrict (Icc (0 : ℝ) 1),
      ∑ i, (w i : ℝ≥0∞) * transportCost 2 (horizontalLayer μ l) (horizontalLayer (ν i) l) ≤
        ∑ i, (w i : ℝ≥0∞) * transportCost 2 (horizontalLayer η l) (horizontalLayer (ν i) l)) :
    ∑ i, (w i : ℝ≥0∞) * layerwiseCost μ (ν i) ≤ ∑ i, (w i : ℝ≥0∞) * layerwiseCost η (ν i) := by
  simp only [layerwiseCost, mul_add, Finset.sum_add_distrib]
  apply add_le_add hd
  have exchange (K : ι → ℝ → ℝ≥0∞)
      (hK : ∀ i, AEMeasurable (K i) (volume.restrict (Icc (0 : ℝ) 1))) :
      (∫⁻ l in Icc (0 : ℝ) 1, ∑ i, (w i : ℝ≥0∞) * K i l) =
        ∑ i, (w i : ℝ≥0∞) * ∫⁻ l in Icc (0 : ℝ) 1, K i l := by
    rw [lintegral_finsetSum' Finset.univ (f := fun i l ↦ (w i : ℝ≥0∞) * K i l)
      (fun i _ ↦ aemeasurable_const.mul (hK i))]
    exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul'' _ (hK i)
  exact (exchange _ hm).symm.le.trans ((lintegral_mono_ae hl).trans (exchange _ he).le)

/-- Given any atomless real probability depth law `η` and any horizontal Markov kernel `κ` on
real ranks (with target a measurable space), some probability law has depth marginal `η` and
rescaled joint law `dl ⊗ κ`, where `dl` is Lebesgue measure restricted to `[0,1]`.
Thus an arbitrary measurable choice of horizontal probability layers is compatible with any
atomless depth law, without requiring a strictly increasing depth cdf.

Sources: Kim, Pass and Schneider, reconstruction following Proposition 2.5,
https://doi.org/10.2140/paa.2020.2.581. -/
theorem exists_law_of_depth_and_layers {X : Type*} [MeasurableSpace X]
    (η : ProbabilityMeasure ℝ) [NullSingletonClass (η : Measure ℝ)]
    (κ : Kernel ℝ X) [IsMarkovKernel κ] :
    ∃ μ : AtomlessDepthLaw X, (μ.1 : Measure (ℝ × X)).fst = η ∧
      depthRescale μ.1 = volume.restrict (Icc (0 : ℝ) 1) ⊗ₘ κ := by
  let U : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
  let R : Measure (ℝ × X) := U ⊗ₘ κ
  have hR : R.fst = U := Measure.fst_compProd _ _
  let Q := cdfQuantile (η : Measure ℝ)
  have hQ : Measurable Q := measurable_cdfQuantile _
  let q : ℝ × X → ℝ × X := fun z ↦ (Q z.1, z.2)
  have hfst : Measurable (Prod.fst : ℝ × X → ℝ) := measurable_fst
  have hQ' : Measurable (fun z : ℝ × X ↦ Q z.1) := hQ.comp hfst
  have hq : Measurable q := hQ'.prodMk measurable_snd
  let μ : ProbabilityMeasure (ℝ × X) := ⟨R.map q, inferInstance⟩
  have hμ : (μ : Measure (ℝ × X)).fst = η := by
    calc
      _ = R.map (fun z ↦ Q z.1) := Measure.fst_map_prodMk (μ := R) hQ' measurable_snd
      _ = R.fst.map Q := (Measure.map_map hQ hfst).symm
      _ = _ := by rw [hR]; exact map_cdfQuantile_restrict_Icc _
  refine ⟨⟨μ, by rw [hμ]; infer_instance⟩, hμ, ?_⟩
  change (μ : Measure (ℝ × X)).map (fun z ↦ (cdf (μ : Measure (ℝ × X)).fst z.1, z.2)) = R
  rw [hμ]
  change (R.map q).map (fun z ↦ (cdf (η : Measure ℝ) z.1, z.2)) = R
  have hc : Continuous (cdf (η : Measure ℝ)) := continuous_iff_continuousAt.mpr fun x ↦
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ x).mpr (measure_singleton x)
  have hF : Measurable (fun z : ℝ × X ↦ (cdf (η : Measure ℝ) z.1, z.2)) :=
    (hc.measurable.comp hfst).prodMk measurable_snd
  rw [Measure.map_map hF hq]
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := R))
  have hmem : ∀ᵐ z ∂R, z.1 ∈ Ioo (0 : ℝ) 1 := by
    apply ae_of_ae_map (p := fun l : ℝ ↦ l ∈ Ioo (0 : ℝ) 1) hfst.aemeasurable
    change ∀ᵐ l ∂R.fst, l ∈ Ioo (0 : ℝ) 1
    rw [hR]
    change ∀ᵐ l ∂volume.restrict (Icc (0 : ℝ) 1), l ∈ Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with z hz
  exact Prod.ext (cdf_cdfQuantile_eq_of_continuous _ hc hz) rfl

end RootSystemMeasure
