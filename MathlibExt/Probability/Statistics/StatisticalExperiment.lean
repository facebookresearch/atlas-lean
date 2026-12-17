/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.VectorMeasure.Relations

/-!
# Statistical experiments and dominated experiments

A statistical experiment is a family of probability measures `P_θ` on one measurable sample space,
indexed by a nonempty parameter set `Θ` that carries no measurable structure. Its L-space consists
of the finite signed measures that are absolutely continuous with respect to a countable convex
combination of the `P_θ`, and it is dominated when one σ-finite measure dominates every `P_θ`.

## Main definitions

* `MathlibExt.Probability.Statistics.StatisticalExperiment`: a statistical experiment.
* `MathlibExt.Probability.Statistics.StatisticalExperiment.lSpace`: its L-space.
* `MathlibExt.Probability.Statistics.StatisticalExperiment.IsDominated`: the experiment is
  dominated.

## References

* [E. Torgersen, *Comparison of Statistical Experiments*
  (Sections 1.1–1.4, and Chapter 5, "L-spaces", p. 207; not read;
  unverified)][torgersen1991comparison]
* [L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*
  (Chapter 1, Sections 1–2, and Chapter 6; not read; unverified)][lecam1986asymptotic]
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MathlibExt.Probability.Statistics

/-- **Statistical experiment.** A statistical experiment `E = (𝓧, {P_θ : θ ∈ Θ})` consists of a
sample space `𝓧` with its σ-algebra, a nonempty parameter set `Θ`, and for each `θ ∈ Θ` a
probability measure `P_θ = E.law θ` on `𝓧`. The parameter set carries no measurable structure.

Source: [E. Torgersen, *Comparison of Statistical Experiments*
(Sections 1.1–1.4; not read; unverified)][torgersen1991comparison];
[L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*
(Chapter 1, Sections 1–2; not read; unverified)][lecam1986asymptotic]. -/
structure StatisticalExperiment (Θ : Type*) (𝓧 : Type*) [MeasurableSpace 𝓧] where
  /-- The law `P_θ` of the observation under the parameter `θ`. -/
  law : Θ → ProbabilityMeasure 𝓧
  /-- The parameter set is nonempty. -/
  nonempty : Nonempty Θ

namespace StatisticalExperiment

variable {Θ 𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **L-space of a statistical experiment.** For an experiment `E` with laws `P_θ`, `L(E)` is the
set of finite signed measures `ν` on `𝓧` that are absolutely continuous with respect to some
countable convex combination `∑_{j ≥ 0} c_j P_{θ_j}` with every `c_j > 0` and `∑_j c_j = 1`:
every measurable set that the combination gives measure zero has `ν`-measure zero. The parameters
`θ_j` may repeat, so finite convex combinations with positive weights are included.

Source: [E. Torgersen, *Comparison of Statistical Experiments*
(Sections 1.1–1.4, and Chapter 5, "L-spaces", p. 207; not read;
unverified)][torgersen1991comparison];
[L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*
(Chapter 1, Sections 1–2; not read; unverified)][lecam1986asymptotic]. -/
def lSpace (E : StatisticalExperiment Θ 𝓧) : Set (SignedMeasure 𝓧) :=
  {ν | ∃ (θ : ℕ → Θ) (c : ℕ → ℝ≥0), (∀ j, 0 < c j) ∧ ∑' j, c j = 1 ∧
    ν ≪ᵥ (Measure.sum fun j => (c j : ℝ≥0∞) • ((E.law (θ j) : Measure 𝓧))).toENNRealVectorMeasure}

/-- **Dominated experiment.** An experiment `E` with laws `P_θ` is dominated when there is a
σ-finite measure `μ` on `𝓧` with `P_θ ≪ μ` for every `θ ∈ Θ`.

Source: [E. Torgersen, *Comparison of Statistical Experiments*
(Sections 1.1–1.4; not read; unverified)][torgersen1991comparison];
[L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*
(Chapter 1, Sections 1–2, and Chapter 6; not read; unverified)][lecam1986asymptotic]. -/
def IsDominated (E : StatisticalExperiment Θ 𝓧) : Prop :=
  ∃ μ : Measure 𝓧, SigmaFinite μ ∧ ∀ θ, (E.law θ : Measure 𝓧) ≪ μ

end StatisticalExperiment

end MathlibExt.Probability.Statistics
