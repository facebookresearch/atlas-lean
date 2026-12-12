/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AtomlessCdfTransform
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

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
  calc
    _ = (μ : Measure (ℝ × X)).map (fun z ↦ F z.1) :=
      Measure.fst_map_prodMk (μ := (μ : Measure (ℝ × X)))
        (X := fun z ↦ F z.1) (Y := Prod.snd) (hF.comp measurable_fst) measurable_snd
    _ = _ := (Measure.map_map hF measurable_fst).symm

/-- A probability measure on real depth and a nonempty standard Borel horizontal space with
atomless depth marginal admits horizontal probability layers after CDF rescaling: the rescaled
joint law is the composition-product of uniform Lebesgue levels and a Markov kernel.

Sources: Kim, Pass and Schneider, *Optimal transport and barycenters for dendritic measures*,
Definitions 2.1–2.2, https://doi.org/10.2140/paa.2020.2.581; the atomless version is derived here. -/
theorem exists_horizontalLayers {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (μ : ProbabilityMeasure (ℝ × X)) [NullSingletonClass (μ : Measure (ℝ × X)).fst] :
    ∃ κ : Kernel ℝ X, IsMarkovKernel κ ∧
      (volume.restrict (Icc (0 : ℝ) 1)) ⊗ₘ κ = depthRescale μ := by
  have : IsFiniteMeasure (depthRescale μ) := by unfold depthRescale; infer_instance
  refine ⟨(depthRescale μ).condKernel, inferInstance, ?_⟩
  have h := Measure.disintegrate (depthRescale μ) (depthRescale μ).condKernel
  rwa [fst_depthRescale, map_cdf_of_noAtoms] at h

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

end RootSystemMeasure
