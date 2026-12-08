/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

@[expose] public section

open MeasureTheory

namespace MathlibExt.Economics.StaggeredAdoptionPanelWanted

/-- The conditional mean on an adoption cohort, using Mathlib's set average. -/
noncomputable def cohortMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → WithTop ℕ) (g : WithTop ℕ) (Z : Ω → ℝ) : ℝ :=
  ⨍ i in {i | G i = g}, Z i ∂μ

/-- Conditions defining a staggered-adoption panel with never-treated comparisons. -/
structure PanelDesignConditions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) (𝒢 : Set (WithTop ℕ)) (D : ℕ → Ω → ℕ) (G : Ω → WithTop ℕ)
    (Y : WithTop ℕ → ℕ → Ω → ℝ) (Yobs : ℕ → Ω → ℝ)
    (ATT : ℕ → ℕ → ℝ) : Prop where
  periods : 2 ≤ T
  cohort_dates : ∀ g ∈ 𝒢, g = ⊤ ∨ ∃ n ∈ Set.Icc 2 T, g = (n : WithTop ℕ)
  cohort_mem : ∀ i, G i ∈ 𝒢
  never_cohort : (⊤ : WithTop ℕ) ∈ 𝒢
  cohort_measurable : ∀ g ∈ 𝒢, MeasurableSet {i | G i = g}
  finite_cohort_mass : ∀ g : ℕ, (g : WithTop ℕ) ∈ 𝒢 →
    0 < μ {i | G i = (g : WithTop ℕ)}
  never_treated_mass : 0 < μ {i | G i = ⊤}
  binary : ∀ i, ∀ t ∈ Set.Icc 1 T, D t i = 0 ∨ D t i = 1
  initially_untreated : ∀ i, D 1 i = 0
  irreversible : ∀ i, ∀ t ∈ Set.Ico 1 T, D t i ≤ D (t + 1) i
  first_treatment : ∀ i, ∀ g : ℕ,
    G i = (g : WithTop ℕ) ↔
      g ∈ Set.Icc 2 T ∧ D g i = 1 ∧ ∀ t ∈ Set.Ico 1 g, D t i = 0
  never_treated : ∀ i, G i = ⊤ ↔ ∀ t ∈ Set.Icc 1 T, D t i = 0
  outcome_integrable : ∀ g ∈ 𝒢, ∀ t ∈ Set.Icc 1 T, Integrable (Y g t) μ
  consistency : ∀ i, ∀ t ∈ Set.Icc 1 T, Yobs t i = Y (G i) t i
  group_time_att : ∀ g : ℕ, (g : WithTop ℕ) ∈ 𝒢 → ∀ t ∈ Set.Icc g T,
    ATT g t = cohortMean μ G (g : WithTop ℕ)
      (fun i => Y (g : WithTop ℕ) t i - Y ⊤ t i)
  no_anticipation : ∀ g : ℕ, (g : WithTop ℕ) ∈ 𝒢 → ∀ t ∈ Set.Ico 1 g,
    cohortMean μ G (g : WithTop ℕ) (Y (g : WithTop ℕ) t) =
      cohortMean μ G (g : WithTop ℕ) (Y ⊤ t)
  parallel_trends : ∀ g : ℕ, (g : WithTop ℕ) ∈ 𝒢 → ∀ t ∈ Set.Icc g T,
    cohortMean μ G (g : WithTop ℕ) (fun i => Y ⊤ t i - Y ⊤ (t - 1) i) =
      cohortMean μ G ⊤ (fun i => Y ⊤ t i - Y ⊤ (t - 1) i)

/-- **Staggered-adoption panel design and cohort parallel trends.**
The wanted definition is a predicate on the supplied population panel, specified exactly
by `PanelDesignConditions`.
Units form a probability space, periods are `1, …, T` with `T ≥ 2`, treatment is binary,
initially absent and irreversible, and adoption cohorts are the first treated dates or `⊤`
for never-treated units. Outcomes are cohort-indexed, observed outcomes satisfy consistency,
and group-time ATT is the cohort mean of the treatment effect at every `g ≤ t ≤ T`.
No anticipation is equality of cohort means before adoption. Parallel trends compares each
finite cohort with never-treated units at every `g ≤ t ≤ T`.

For well-defined conditional means, cohort events are measurable, every listed finite cohort
and the never-treated cohort have positive probability, and all listed potential outcomes have
finite first moments. Thus `𝒢` is the support of the cohort distribution. Natural-number
outcome indices outside `1, …, T` are unused; because finite cohorts start at 2, all predecessor
periods in parallel trends lie in the panel. These regularity conditions make the set averages
genuine conditional expectations.

Sources: Brantly Callaway and Pedro H. C. Sant'Anna, "Difference-in-Differences with multiple
time periods", Journal of Econometrics 225(2):200–230 (2021), Section 2, Assumptions 1–4
(no anticipation and never-treated parallel trends with `δ = 0`, without covariates),
https://doi.org/10.1016/j.jeconom.2020.12.001; Andrew Goodman-Bacon,
"Difference-in-differences with variation in treatment timing", Journal of Econometrics
225(2):254–277 (2021), Section 2, https://doi.org/10.1016/j.jeconom.2021.03.014. -/
def_wanted staggeredAdoptionPanelDesign {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℕ) (𝒢 : Set (WithTop ℕ)) (D : ℕ → Ω → ℕ)
    (G : Ω → WithTop ℕ) (Y : WithTop ℕ → ℕ → Ω → ℝ) (Yobs : ℕ → Ω → ℝ)
    (ATT : ℕ → ℕ → ℝ) :
    { isDesign : Prop // isDesign ↔ PanelDesignConditions μ T 𝒢 D G Y Yobs ATT }

end MathlibExt.Economics.StaggeredAdoptionPanelWanted
