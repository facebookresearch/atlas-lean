/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The exposed and fresh experiment laws and their width average adapt
`lean/ComparatorChallenges/GaussianReplacement.lean` (lines 230–235, 303–317),
in openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
Licensed under the Apache License, Version 2.0 (see `lean/LICENSE` in openai/math).
Authors: OpenAI (project attribution in `lean/formalization.yaml` at the cited revision).
File-history author: Anonymous. No copyright holder is stated in the cited source file
or in the pinned repository's license files.
-/

module

public import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
public import MathlibExt.Probability.SubsphereRegressionModel

/-!
# Conditional information in noiseless Gaussian regression

Condition on the rows and their exact labels, for either an actual row law or a law with
independent fresh rows. The quantities are conditional mutual information for probability
laws and use the unnormalized conditional KL quantity for general finite laws.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MathlibExt.Probability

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

/-- The conditional KL quantity for signal and state given the rows and their exact labels,
computed from the actual joint law without assuming independence. It is conditional mutual
information for a probability law and is unnormalized for a general finite measure. -/
@[expose] noncomputable def exposedInformation {d k : ℕ} {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    (P : Measure ((Signal d × W) × Rows k d)) [IsFiniteMeasure P] : ℝ≥0∞ := by
  letI : CompactSpace (Signal d) := Metric.sphere.compactSpace 0 1
  exact conditionalMutualInformation (P.map exposedJointMap)

/-- The conditional KL quantity after adjoining `k` independent standard Gaussian rows.
It is conditional mutual information when the signal–state law is a probability measure;
otherwise it is unnormalized and retains the mass of that law. -/
@[expose] noncomputable def freshInformation {d : ℕ} {W : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    (P : Measure (Signal d × W)) [IsFiniteMeasure P] (k : ℕ) : ℝ≥0∞ :=
  exposedInformation (P.prod (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin d)) k))

/-- The first width used in the fresh average, `⌈d/4⌉`. -/
@[expose] def hybridFirst (d : ℕ) : ℕ := (d + 3) / 4

/-- The last width used in the fresh average, `⌊d/2⌋`. -/
@[expose] def hybridLast (d : ℕ) : ℕ := d / 2

/-- The width-average denominator: subtract the first width from the last in `ℕ`, then add one.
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
