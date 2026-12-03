/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw

import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic.LinearCombination

/-!
# Generation time inferred from mutation-type ratios

Model the expected number of de novo mutations of one type that a child inherits from a parent
as linear in that parent's age at conception (`ParentalAgeEffects`): with paternal slope `βp`,
paternal intercept `αp`, maternal slope `βm` and maternal intercept `αm`, the mean is
`βp * Gp + αp` from a father of age `Gp` (`paternalMean`) and `βm * Gm + αm` from a mother of
age `Gm` (`maternalMean`), and the observed counts are Poisson with these means at ages where
the means are nonnegative. The parameters are arbitrary real numbers, so a mean can be negative,
and then it is no Poisson mean. Where the means are nonnegative, the sum of the two means
(`expectedCount`) is the expected count of the type per generation, and for two mutation types
`1` and `2` the expected ratio of their counts per generation is the ratio of their expected
counts (`expectedRatio`),

`ρ₁₂(Gp, Gm) = ((βp¹ * Gp + αp¹) + (βm¹ * Gm + αm¹)) / ((βp² * Gp + αp²) + (βm² * Gm + αm²))`.

Gao et al. (2023) estimate the slopes and intercepts from de novo mutations in parent–offspring
trios, and ask which parental ages give the ratio `R` of the two types observed among
polymorphisms that arose in a past time window: those with `ρ₁₂(Gp, Gm) = R`. They note that
these ages satisfy a linear constraint, and solve `ρ₁₂(Gp, Gm) = R` together with a fixed ratio
`Gp / Gm = γ` of paternal to maternal age. The explicit linear equation and its closed-form
solution on the line `Gp = γ * Gm` (`impliedMaternalAge`), which the source does not write out,
are derived from the model, as is the comparison of the ages that two observed ratios imply.

## Main results

* `generationTime_of_mutationTypeRatios`, for real parameters and ages:
  - if, at ages where the paternal and maternal means are nonnegative, the paternal and maternal
    counts of each of two types are random counts with Poisson laws of these means (with no
    independence assumed), the expected count of each type per generation is `expectedCount`,
    and the ratio of the expected counts of the two types is `expectedRatio`;
  - at ages where `expectedCount e₂ Gp Gm` is positive, `ρ₁₂(Gp, Gm) = R` holds exactly
    when `(βp¹ - R * βp²) * Gp + (βm¹ - R * βm²) * Gm = R * (αp² + αm²) - (αp¹ + αm¹)`;
  - if `D = γ * (βp¹ - R * βp²) + (βm¹ - R * βm²) ≠ 0`, the only ages satisfying this
    equation and `Gp = γ * Gm` are `Gm = (R * (αp² + αm²) - (αp¹ + αm¹)) / D` and
    `Gp = γ * Gm`;
  - if the observed ratios of two pairs of mutation types, both with nonzero `D`, are explained
    by one pair of ages `(γ * Gm, Gm)` in a set `A`, at which `expectedCount` is positive for both
    denominator types, then the maternal ages the two ratios imply are equal and the implied ages
    lie in `A`.

## References

* Z. Gao, Y. Zhang, N. Cramer, M. Przeworski, P. Moorjani, *Limited role of generation time
  changes in driving the evolution of the mutation spectrum in humans*, eLife 12 (2023), e81188,
  Results (Figures 3 and 4) and Materials and methods, "Quantification of parental age effects on
  DNM counts and ratios" and "Inference of generation time corresponding to the observed
  polymorphism ratios". <https://doi.org/10.7554/eLife.81188>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios

/-- **Parental-age effects on de novo mutations of one type** (Gao et al. 2023, Materials and
methods). The model's mean number of de novo mutations of the type that a child inherits from
its father is `paternalSlope * Gp + paternalIntercept` when the father's age at conception is
`Gp` (`paternalMean`), and from its mother `maternalSlope * Gm + maternalIntercept` when the
mother's age at conception is `Gm` (`maternalMean`); where such a mean is nonnegative, the count
is modelled as Poisson with that mean. The four parameters are arbitrary real numbers (in the
source, maximum-likelihood estimates from parent–offspring trios); an intercept extrapolates a
mean to age zero, and an intercept or a mean may be negative. -/
structure ParentalAgeEffects where
  /-- The paternal slope `βp`: the increase of the paternal mean per year of the father's
  age. -/
  paternalSlope : ℝ
  /-- The paternal intercept `αp`: the paternal mean extrapolated to paternal age zero. -/
  paternalIntercept : ℝ
  /-- The maternal slope `βm`: the increase of the maternal mean per year of the mother's
  age. -/
  maternalSlope : ℝ
  /-- The maternal intercept `αm`: the maternal mean extrapolated to maternal age zero. -/
  maternalIntercept : ℝ

/-- **Paternal mean of a mutation type.** The model's mean number of de novo mutations of the
type that a child inherits from a father of age `Gp` at conception,
`paternalMean e Gp = e.paternalSlope * Gp + e.paternalIntercept`, that is `βp * Gp + αp`. The
parameters are arbitrary real numbers, so it may be negative; where it is nonnegative, it is the
expected value of a paternal count that is Poisson with this mean
(`generationTime_of_mutationTypeRatios`). -/
def paternalMean (e : ParentalAgeEffects) (Gp : ℝ) : ℝ :=
  e.paternalSlope * Gp + e.paternalIntercept

/-- **Maternal mean of a mutation type.** The model's mean number of de novo mutations of the
type that a child inherits from a mother of age `Gm` at conception,
`maternalMean e Gm = e.maternalSlope * Gm + e.maternalIntercept`, that is `βm * Gm + αm`. The
parameters are arbitrary real numbers, so it may be negative; where it is nonnegative, it is the
expected value of a maternal count that is Poisson with this mean
(`generationTime_of_mutationTypeRatios`). -/
def maternalMean (e : ParentalAgeEffects) (Gm : ℝ) : ℝ :=
  e.maternalSlope * Gm + e.maternalIntercept

/-- **Expected count of a mutation type per generation.** The model's mean number of de novo
mutations of the type in a child whose father is `Gp` and whose mother is `Gm` years old at
conception, the sum of the paternal and maternal means:
`expectedCount e Gp Gm = paternalMean e Gp + maternalMean e Gm = (βp * Gp + αp) + (βm * Gm + αm)`.
Where both means are nonnegative, it is the expected value `E[Xp + Xm]` of the child's count of
the type, for paternal and maternal counts `Xp` and `Xm` that are Poisson with these means
(`generationTime_of_mutationTypeRatios`); otherwise it is only the sum of the two linear
formulas. -/
def expectedCount (e : ParentalAgeEffects) (Gp Gm : ℝ) : ℝ :=
  paternalMean e Gp + maternalMean e Gm

/-- **Expected ratio of two mutation types** (Gao et al. 2023, Materials and methods). For
mutation types `1` and `2` with parental-age effects `e₁` and `e₂`, the ratio of their model mean
counts per generation (`expectedCount`) at paternal age `Gp` and maternal age `Gm`, which is the
ratio of their expected counts where the four parental means are nonnegative,
`ρ₁₂(Gp, Gm) = expectedCount e₁ Gp Gm / expectedCount e₂ Gp Gm`, that is
`((βp¹ * Gp + αp¹) + (βm¹ * Gm + αm¹)) / ((βp² * Gp + αp²) + (βm² * Gm + αm²))` with
`βp¹ = e₁.paternalSlope`, `αp¹ = e₁.paternalIntercept`, `βm¹ = e₁.maternalSlope`,
`αm¹ = e₁.maternalIntercept`, and likewise for `e₂`. It is `0` when `expectedCount e₂ Gp Gm = 0`
(Lean's `x / 0 = 0`). -/
noncomputable def expectedRatio (e₁ e₂ : ParentalAgeEffects) (Gp Gm : ℝ) : ℝ :=
  expectedCount e₁ Gp Gm / expectedCount e₂ Gp Gm

/-- **Maternal age implied by an observed ratio at a fixed age ratio.** For mutation types `1`
and `2` with parental-age effects `e₁` and `e₂`, an observed ratio `R` of their counts and a
ratio `γ` of paternal to maternal age, the maternal age
`(R * (αp² + αm²) - (αp¹ + αm¹)) / (γ * (βp¹ - R * βp²) + (βm¹ - R * βm²))`, where
`βp¹ = e₁.paternalSlope`, `αp¹ = e₁.paternalIntercept`, `βm¹ = e₁.maternalSlope`,
`αm¹ = e₁.maternalIntercept`, and likewise for `e₂`. When the denominator is nonzero, this
maternal age `Gm`, with the paternal age `Gp = γ * Gm`, is the only solution on the line
`Gp = γ * Gm` of the linear equation to which `expectedRatio e₁ e₂ Gp Gm = R` reduces where
`expectedCount e₂ Gp Gm` is positive (`generationTime_of_mutationTypeRatios`). When the
denominator is `0` the value is `0` (Lean's `x / 0 = 0`). -/
noncomputable def impliedMaternalAge (e₁ e₂ : ParentalAgeEffects) (R γ : ℝ) : ℝ :=
  (R * (e₂.paternalIntercept + e₂.maternalIntercept) -
      (e₁.paternalIntercept + e₁.maternalIntercept)) /
    (γ * (e₁.paternalSlope - R * e₂.paternalSlope) +
      (e₁.maternalSlope - R * e₂.maternalSlope))

/- The expected value of the sum of two counts with Poisson laws of means `r` and `s` is `r + s`,
by linearity of expectation (no independence is needed); each mean is the Poisson mean
`integral_natCast_poissonMeasure`. -/
private lemma integral_add_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ} {r s : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P)
    (hY : HasLaw Y (poissonMeasure s) P) :
    ∫ ω, ((X ω + Y ω : ℕ) : ℝ) ∂P = r + s := by
  have hmean : ∀ {Z : Ω → ℕ} {t : ℝ≥0}, HasLaw Z (poissonMeasure t) P →
      Integrable (fun ω => (Z ω : ℝ)) P ∧ ∫ ω, (Z ω : ℝ) ∂P = t := fun {Z t} hZ =>
    ⟨hZ.integrable_comp (integrable_natCast_poissonMeasure t),
      (hZ.integral_comp measurable_from_nat.aestronglyMeasurable).trans
        (integral_natCast_poissonMeasure t)⟩
  push_cast
  rw [integral_add (hmean hX).1 (hmean hY).1, (hmean hX).2, (hmean hY).2]

/- The ratio equation is the linear constraint where the expected count of type `2` is
nonzero. -/
private lemma expectedRatio_eq_iff {e₁ e₂ : ParentalAgeEffects} {R Gp Gm : ℝ}
    (h : expectedCount e₂ Gp Gm ≠ 0) :
    expectedRatio e₁ e₂ Gp Gm = R ↔
      (e₁.paternalSlope - R * e₂.paternalSlope) * Gp +
          (e₁.maternalSlope - R * e₂.maternalSlope) * Gm =
        R * (e₂.paternalIntercept + e₂.maternalIntercept) -
          (e₁.paternalIntercept + e₁.maternalIntercept) := by
  rw [expectedRatio, div_eq_iff h]
  unfold expectedCount paternalMean maternalMean
  constructor <;> intro h' <;> linear_combination h'

/- On the line `Gp = γ * Gm`, the linear constraint has the single solution
`impliedMaternalAge` when its denominator is nonzero. -/
private lemma constraint_and_eq_mul_iff {e₁ e₂ : ParentalAgeEffects} {R γ : ℝ}
    (hD : γ * (e₁.paternalSlope - R * e₂.paternalSlope) +
      (e₁.maternalSlope - R * e₂.maternalSlope) ≠ 0) (Gp Gm : ℝ) :
    ((e₁.paternalSlope - R * e₂.paternalSlope) * Gp +
          (e₁.maternalSlope - R * e₂.maternalSlope) * Gm =
        R * (e₂.paternalIntercept + e₂.maternalIntercept) -
          (e₁.paternalIntercept + e₁.maternalIntercept) ∧ Gp = γ * Gm) ↔
      (Gm = impliedMaternalAge e₁ e₂ R γ ∧ Gp = γ * impliedMaternalAge e₁ e₂ R γ) := by
  have hg : impliedMaternalAge e₁ e₂ R γ *
      (γ * (e₁.paternalSlope - R * e₂.paternalSlope) +
        (e₁.maternalSlope - R * e₂.maternalSlope)) =
      R * (e₂.paternalIntercept + e₂.maternalIntercept) -
        (e₁.paternalIntercept + e₁.maternalIntercept) :=
    div_mul_cancel₀ _ hD
  constructor
  · rintro ⟨hlin, rfl⟩
    have hGm : Gm = impliedMaternalAge e₁ e₂ R γ := by
      apply mul_right_cancel₀ hD
      linear_combination hlin - hg
    exact ⟨hGm, by rw [hGm]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by linear_combination hg, rfl⟩

/-- **Generation time inferred from mutation-type ratios.** For a mutation type with
parental-age effects `e`, write `βp = e.paternalSlope`, `αp = e.paternalIntercept`,
`βm = e.maternalSlope` and `αm = e.maternalIntercept`, with a superscript for the type: `βp¹` is
`e₁.paternalSlope`, and so on. All parameters, ratios and ages are real numbers.

1. *Expected counts.* Let `Gp` and `Gm` be ages at which the means `paternalMean eₖ Gp` and
   `maternalMean eₖ Gm` of types `k = 1, 2` are nonnegative, and let `Xp₁`, `Xm₁`, `Xp₂`, `Xm₂`
   be random counts on a measure space `(Ω, P)` such that `Xpₖ`, the number of mutations of type
   `k` from the father, is Poisson with mean `paternalMean eₖ Gp`, and `Xmₖ`, the number from
   the mother, is Poisson with mean `maternalMean eₖ Gm`; no independence is assumed. Then, with
   `E[X] = ∫ ω, (X ω : ℝ) ∂P`, the expected count of type `k` per generation is
   `E[Xpₖ + Xmₖ] = expectedCount eₖ Gp Gm`, and the ratio of the expected counts of the two types
   is `E[Xp₁ + Xm₁] / E[Xp₂ + Xm₂] = expectedRatio e₁ e₂ Gp Gm`, which is
   `ρ₁₂(Gp, Gm) = ((βp¹ * Gp + αp¹) + (βm¹ * Gm + αm¹)) / ((βp² * Gp + αp²) + (βm² * Gm + αm²))`.
2. *Linear constraint.* For an observed ratio `R` and ages with `0 < expectedCount e₂ Gp Gm`,
   `expectedRatio e₁ e₂ Gp Gm = R` holds if and only if
   `(βp¹ - R * βp²) * Gp + (βm¹ - R * βm²) * Gm = R * (αp² + αm²) - (αp¹ + αm¹)`.
3. *Fixed age ratio.* If `D = γ * (βp¹ - R * βp²) + (βm¹ - R * βm²) ≠ 0`, the ages satisfying
   this linear equation together with `Gp = γ * Gm` are exactly
   `Gm = impliedMaternalAge e₁ e₂ R γ = (R * (αp² + αm²) - (αp¹ + αm¹)) / D` and `Gp = γ * Gm`.
   For `Gm ≠ 0`, `Gp = γ * Gm` is the fixed ratio `Gp / Gm = γ`.
4. *Incompatible implied ages.* Let `e₃` and `e₄` be the parental-age effects of two more
   mutation types (any of the four types may coincide), `R'` an observed ratio of types `3` and
   `4` with `D' = γ * (βp³ - R' * βp⁴) + (βm³ - R' * βm⁴) ≠ 0` (and `D ≠ 0`), and `A` a set of
   pairs of ages `(Gp, Gm)`. If one maternal age `Gm` with `(γ * Gm, Gm) ∈ A`,
   `0 < expectedCount e₂ (γ * Gm) Gm` and `0 < expectedCount e₄ (γ * Gm) Gm` explains both
   ratios, `expectedRatio e₁ e₂ (γ * Gm) Gm = R` and `expectedRatio e₃ e₄ (γ * Gm) Gm = R'`,
   then the implied maternal ages agree,
   `impliedMaternalAge e₁ e₂ R γ = impliedMaternalAge e₃ e₄ R' γ`, and the implied ages
   `(γ * impliedMaternalAge e₁ e₂ R γ, impliedMaternalAge e₁ e₂ R γ)` lie in `A`. So two
   observed ratios whose implied ages differ, or lie outside `A`, are explained by no ages of `A`
   on the line `Gp = γ * Gm`.

Gao et al. (2023, Materials and methods, "Quantification of parental age effects on DNM counts
and ratios" and "Inference of generation time corresponding to the observed polymorphism
ratios") give the model and the ratio `ρ₁₂`, note that the ages with `ρ₁₂(Gp, Gm) = R` follow a
linear constraint, and solve `ρ₁₂(Gp, Gm) = R` together with `Gp / Gm = γ`; the explicit
equation in 2, its solution in 3 and item 4 are derived from the model. -/
theorem generationTime_of_mutationTypeRatios :
    (∀ (e₁ e₂ : ParentalAgeEffects) (Gp Gm : ℝ) {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) (Xp₁ Xm₁ Xp₂ Xm₂ : Ω → ℕ),
      0 ≤ paternalMean e₁ Gp → 0 ≤ maternalMean e₁ Gm →
      0 ≤ paternalMean e₂ Gp → 0 ≤ maternalMean e₂ Gm →
      HasLaw Xp₁ (poissonMeasure (paternalMean e₁ Gp).toNNReal) P →
      HasLaw Xm₁ (poissonMeasure (maternalMean e₁ Gm).toNNReal) P →
      HasLaw Xp₂ (poissonMeasure (paternalMean e₂ Gp).toNNReal) P →
      HasLaw Xm₂ (poissonMeasure (maternalMean e₂ Gm).toNNReal) P →
      ∫ ω, ((Xp₁ ω + Xm₁ ω : ℕ) : ℝ) ∂P = expectedCount e₁ Gp Gm ∧
        ∫ ω, ((Xp₂ ω + Xm₂ ω : ℕ) : ℝ) ∂P = expectedCount e₂ Gp Gm ∧
        (∫ ω, ((Xp₁ ω + Xm₁ ω : ℕ) : ℝ) ∂P) / (∫ ω, ((Xp₂ ω + Xm₂ ω : ℕ) : ℝ) ∂P) =
          expectedRatio e₁ e₂ Gp Gm) ∧
    (∀ (e₁ e₂ : ParentalAgeEffects) (R Gp Gm : ℝ), 0 < expectedCount e₂ Gp Gm →
      (expectedRatio e₁ e₂ Gp Gm = R ↔
        (e₁.paternalSlope - R * e₂.paternalSlope) * Gp +
            (e₁.maternalSlope - R * e₂.maternalSlope) * Gm =
          R * (e₂.paternalIntercept + e₂.maternalIntercept) -
            (e₁.paternalIntercept + e₁.maternalIntercept))) ∧
    (∀ (e₁ e₂ : ParentalAgeEffects) (R γ : ℝ),
      γ * (e₁.paternalSlope - R * e₂.paternalSlope) +
          (e₁.maternalSlope - R * e₂.maternalSlope) ≠ 0 →
      ∀ Gp Gm : ℝ,
        ((e₁.paternalSlope - R * e₂.paternalSlope) * Gp +
              (e₁.maternalSlope - R * e₂.maternalSlope) * Gm =
            R * (e₂.paternalIntercept + e₂.maternalIntercept) -
              (e₁.paternalIntercept + e₁.maternalIntercept) ∧ Gp = γ * Gm) ↔
          (Gm = impliedMaternalAge e₁ e₂ R γ ∧ Gp = γ * impliedMaternalAge e₁ e₂ R γ)) ∧
    (∀ (e₁ e₂ e₃ e₄ : ParentalAgeEffects) (R R' γ : ℝ) (A : Set (ℝ × ℝ)),
      γ * (e₁.paternalSlope - R * e₂.paternalSlope) +
          (e₁.maternalSlope - R * e₂.maternalSlope) ≠ 0 →
      γ * (e₃.paternalSlope - R' * e₄.paternalSlope) +
          (e₃.maternalSlope - R' * e₄.maternalSlope) ≠ 0 →
      (∃ Gm : ℝ, (γ * Gm, Gm) ∈ A ∧ 0 < expectedCount e₂ (γ * Gm) Gm ∧
        0 < expectedCount e₄ (γ * Gm) Gm ∧ expectedRatio e₁ e₂ (γ * Gm) Gm = R ∧
        expectedRatio e₃ e₄ (γ * Gm) Gm = R') →
      impliedMaternalAge e₁ e₂ R γ = impliedMaternalAge e₃ e₄ R' γ ∧
        (γ * impliedMaternalAge e₁ e₂ R γ, impliedMaternalAge e₁ e₂ R γ) ∈ A) := by
  refine ⟨?_, fun e₁ e₂ R Gp Gm h => expectedRatio_eq_iff h.ne',
    fun e₁ e₂ R γ hD => constraint_and_eq_mul_iff hD, ?_⟩
  · intro e₁ e₂ Gp Gm Ω _ P Xp₁ Xm₁ Xp₂ Xm₂ hp₁ hm₁ hp₂ hm₂ hXp₁ hXm₁ hXp₂ hXm₂
    have h₁ : ∫ ω, ((Xp₁ ω + Xm₁ ω : ℕ) : ℝ) ∂P = expectedCount e₁ Gp Gm := by
      rw [integral_add_of_hasLaw_poissonMeasure hXp₁ hXm₁, Real.coe_toNNReal _ hp₁,
        Real.coe_toNNReal _ hm₁, expectedCount]
    have h₂ : ∫ ω, ((Xp₂ ω + Xm₂ ω : ℕ) : ℝ) ∂P = expectedCount e₂ Gp Gm := by
      rw [integral_add_of_hasLaw_poissonMeasure hXp₂ hXm₂, Real.coe_toNNReal _ hp₂,
        Real.coe_toNNReal _ hm₂, expectedCount]
    exact ⟨h₁, h₂, by rw [h₁, h₂, expectedRatio]⟩
  · rintro e₁ e₂ e₃ e₄ R R' γ A hD hD' ⟨Gm, hA, h₂, h₄, hR, hR'⟩
    have hg : Gm = impliedMaternalAge e₁ e₂ R γ :=
      ((constraint_and_eq_mul_iff hD _ Gm).1 ⟨(expectedRatio_eq_iff h₂.ne').1 hR, rfl⟩).1
    have hg' : Gm = impliedMaternalAge e₃ e₄ R' γ :=
      ((constraint_and_eq_mul_iff hD' _ Gm).1 ⟨(expectedRatio_eq_iff h₄.ne').1 hR', rfl⟩).1
    exact ⟨hg.symm.trans hg', hg ▸ hA⟩

end Domains.Biology.PopulationGenetics.GenerationTimeMutationRatios
