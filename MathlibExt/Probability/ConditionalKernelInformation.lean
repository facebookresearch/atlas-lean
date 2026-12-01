/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The conditional information, exposed experiment and fresh average definitions adapt
`lean/ComparatorChallenges/GaussianReplacement.lean` (lines 96–103, 230–235, 303–316)
in openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
The conditional information definition also adapts
`lean/ComparatorChallenges/PosteriorReplicas.lean` (lines 74–77, 258–262) at the same pin.
Both files are licensed under the Apache License, Version 2.0 (Apache-2.0).
File-history authors for both: Anonymous. Neither file contains its own copyright notice.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import MathlibExt.Probability.SubsphereRegressionModel
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Conditional information from marginal kernels

For a finite law of `(Z, A, B)`, the reference law has the same `Z` marginal and, given
`Z`, the product of the two conditional marginals. Conditional mutual information is the
extended KL divergence of the given law from that reference law, in nats. The conditioning
space is merely measurable. In noiseless Gaussian regression we condition on both the rows
and their exact labels, for either an actual row law or a law with independent fresh rows.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace MathlibExt.Probability

section Kernel

variable {Z A B : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]

/-- Replacing either factor kernel by an almost-everywhere equal s-finite kernel leaves its
product with the other factor unchanged after composition with the base measure. -/
theorem compProd_prod_congr {μ : Measure Z} {κA ηA : Kernel Z A} {κB ηB : Kernel Z B}
    [IsSFiniteKernel κA] [IsSFiniteKernel ηA] [IsSFiniteKernel κB] [IsSFiniteKernel ηB]
    (hA : κA =ᵐ[μ] ηA) (hB : κB =ᵐ[μ] ηB) :
    μ ⊗ₘ (κA ×ₖ κB) = μ ⊗ₘ (ηA ×ₖ ηB) := by
  apply Measure.compProd_congr
  filter_upwards [hA, hB] with z hzA hzB
  rw [Kernel.prod_apply, Kernel.prod_apply, hzA, hzB]

/-- Almost-everywhere equal joint kernels give the same composition-product after taking
products of their respective marginals. -/
theorem compProd_prod_marginals_congr {μ : Measure Z} {κ η : Kernel Z (A × B)}
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (h : κ =ᵐ[μ] η) :
    μ ⊗ₘ (κ.fst ×ₖ κ.snd) = μ ⊗ₘ (η.fst ×ₖ η.snd) := by
  apply compProd_prod_congr
  · filter_upwards [h] with z hz
    rw [Kernel.fst_apply, Kernel.fst_apply, hz]
  · filter_upwards [h] with z hz
    rw [Kernel.snd_apply, Kernel.snd_apply, hz]

variable [StandardBorelSpace A] [StandardBorelSpace B]

/-- Conditional mutual information in nats: KL divergence from the composition-product
of the conditioning marginal with the product of the two marginals of `Q.condKernel`.
If the pair space is empty the value is zero. -/
@[expose] noncomputable def conditionalMutualInformation
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] : ℝ≥0∞ := by
  classical
  exact if h : Nonempty (A × B) then
    letI : Nonempty (A × B) := h
    InformationTheory.klDiv Q (Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd))
  else 0

/-- Conditional information is zero when there are no pairs. -/
theorem conditionalMutualInformation_of_isEmpty
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] [IsEmpty (A × B)] :
    conditionalMutualInformation Q = 0 := by
  have h : ¬ Nonempty (A × B) := fun ⟨p⟩ ↦ isEmptyElim p
  simp only [conditionalMutualInformation, dite_eq_right h]

variable [Nonempty (A × B)]

/-- On a nonempty pair space the definition uses the two marginals of Mathlib's
conditional kernel. -/
theorem conditionalMutualInformation_eq_klDiv
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q] :
    conditionalMutualInformation Q =
      InformationTheory.klDiv Q (Q.fst ⊗ₘ (Q.condKernel.fst ×ₖ Q.condKernel.snd)) := by
  simp only [conditionalMutualInformation, dite_eq_left (inferInstance : Nonempty (A × B))]

/-- For a finite law (in particular a probability law), the conditional information is
unchanged by replacing its marginal kernels on a `Q.fst`-null set. -/
theorem conditionalMutualInformation_eq_klDiv_of_ae_eq
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q]
    (κA : Kernel Z A) (κB : Kernel Z B) [IsSFiniteKernel κA] [IsSFiniteKernel κB]
    (hA : Q.condKernel.fst =ᵐ[Q.fst] κA) (hB : Q.condKernel.snd =ᵐ[Q.fst] κB) :
    conditionalMutualInformation Q = InformationTheory.klDiv Q (Q.fst ⊗ₘ (κA ×ₖ κB)) := by
  rw [conditionalMutualInformation_eq_klDiv Q, compProd_prod_congr hA hB]

/-- Any finite disintegration of `Q` can be used instead of the chosen conditional kernel. -/
theorem conditionalMutualInformation_eq_klDiv_of_disintegration
    (Q : Measure (Z × (A × B))) [IsFiniteMeasure Q]
    (κ : Kernel Z (A × B)) [IsFiniteKernel κ] (hκ : Q = Q.fst ⊗ₘ κ) :
    conditionalMutualInformation Q =
      InformationTheory.klDiv Q (Q.fst ⊗ₘ (κ.fst ×ₖ κ.snd)) := by
  have h : κ =ᵐ[Q.fst] Q.condKernel := eq_condKernel_of_measure_eq_compProd κ hκ
  rw [conditionalMutualInformation_eq_klDiv Q, compProd_prod_marginals_congr h.symm]

end Kernel

namespace SubsphereRegression

/-- The unit signal sphere in `d` real dimensions. -/
noncomputable abbrev Signal (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- An ordered array of `k` Euclidean rows in dimension `d`. -/
abbrev Rows (k d : ℕ) := Fin k → EuclideanSpace ℝ (Fin d)

/-- The exact labels of all rows, with the same row–signal inner product as `FixedStream.run`. -/
@[expose] noncomputable def rowLabels {d k : ℕ} (g : Rows k d)
    (s : EuclideanSpace ℝ (Fin d)) : Fin k → ℝ :=
  fun i ↦ ⟪g i, s⟫

/-- The exact labels are jointly measurable in the rows and the signal. -/
theorem measurable_rowLabels {d k : ℕ} :
    Measurable (fun p : Rows k d × EuclideanSpace ℝ (Fin d) ↦ rowLabels p.1 p.2) := by
  have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, p.2⟫) := (continuous_fst.inner continuous_snd).measurable
  apply measurable_pi_iff.mpr
  intro i
  have hpair : Measurable (fun p : Rows k d × EuclideanSpace ℝ (Fin d) ↦ (p.1 i, p.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  simpa only [rowLabels, Function.comp_def] using hinner.comp hpair

/-- Reorder an actual sample from `((S, W), G)` to `((G, GS), (S, W))`, using exact labels. -/
@[expose] noncomputable def exposedJointMap {d k : ℕ} {W : Type*}
    (p : (Signal d × W) × Rows k d) : (Rows k d × (Fin k → ℝ)) × (Signal d × W) :=
  ((p.2, rowLabels p.2 p.1.1), p.1)

/-- The rows and labels used for conditioning, as well as the retained signal and state,
are measurable functions of the original sample. -/
theorem measurable_exposedJointMap {d k : ℕ} {W : Type*} [MeasurableSpace W] :
    Measurable (exposedJointMap (d := d) (k := k) (W := W)) := by
  have hs : Measurable (fun p : (Signal d × W) × Rows k d ↦
      (p.1.1 : EuclideanSpace ℝ (Fin d))) := measurable_subtype_coe.comp measurable_fst.fst
  have hlabels : Measurable (fun p : (Signal d × W) × Rows k d ↦ rowLabels p.2 p.1.1) :=
    (measurable_rowLabels (d := d) (k := k)).comp (measurable_snd.prodMk hs)
  exact (measurable_snd.prodMk hlabels).prodMk measurable_fst

/-- The information between signal and state given the rows and their exact labels, computed
from the pushforward of the actual finite law, without any independence assumption. -/
@[expose] noncomputable def exposedInformation {d k : ℕ} {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    (P : Measure ((Signal d × W) × Rows k d)) [IsFiniteMeasure P] : ℝ≥0∞ := by
  letI : CompactSpace (Signal d) := Metric.sphere.compactSpace 0 1
  exact conditionalMutualInformation (P.map exposedJointMap)

/-- Exposed information after adjoining `k` independent standard Gaussian rows to a finite
signal–state law. -/
@[expose] noncomputable def freshInformation {d : ℕ} {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    (P : Measure (Signal d × W)) [IsFiniteMeasure P] (k : ℕ) : ℝ≥0∞ :=
  exposedInformation (P.prod (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin d)) k))

/-- The first width used in the fresh average, `⌈d/4⌉`. -/
@[expose] def hybridFirst (d : ℕ) : ℕ := (d + 3) / 4

/-- The last width used in the fresh average, `⌊d/2⌋`. -/
@[expose] def hybridLast (d : ℕ) : ℕ := d / 2

/-- The source denominator: subtract the first width from the last in `ℕ`, then add one.
In particular, it is one even when the width interval is empty. -/
@[expose] def hybridCount (d : ℕ) : ℕ := hybridLast d - hybridFirst d + 1

/-- Sum the totalized real projections of the fresh information over the inclusive width
interval and divide by `hybridCount d`. An infinite term projects to zero, and an empty
interval gives a zero numerator. -/
@[expose] noncomputable def averagedFreshInformation {d : ℕ} {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    (P : Measure (Signal d × W)) [IsFiniteMeasure P] : ℝ :=
  (∑ k ∈ Finset.Icc (hybridFirst d) (hybridLast d), (freshInformation P k).toReal) /
    (hybridCount d : ℝ)

end SubsphereRegression
end MathlibExt.Probability
