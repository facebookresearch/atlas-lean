/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability

abbrev FamilySpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 4))

/-- Coordinates are offspring environment, offspring genetics, two parental liabilities,
then the liabilities of `n` full siblings. The variances are `1 - h2` (environment), `h2`
(genetics) and `1` (each parent and sibling). The environment coordinate has covariance `0` with
every other coordinate, the two parents have covariance `0` with each other, and any other two
distinct coordinates have covariance `h2 / 2`. For `n = 1` this is the five-dimensional family
covariance matrix of Hujoel et al. (2020), Methods, Equation 1. -/
noncomputable def familyCovariance (n : ℕ) (h2 : ℝ) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 0 then 1 - h2 else if i.val = 1 then h2 else 1
    else if i.val = 0 ∨ j.val = 0 then 0
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 0
    else h2 / 2

noncomputable def familyLaw (n : ℕ) (h2 : ℝ) : Measure (FamilySpace n) :=
  multivariateGaussian 0 (familyCovariance n h2)

/-- Individual coordinates are offspring, parent 1, parent 2, then full siblings. The liability of
individual `i` for a family vector `x` is `x 0 + x 1` (environment plus genetics) for the
offspring (`i = 0`), and the coordinate `x (i + 1)` for parent 1, parent 2 and the full
siblings. -/
def familyLiability (n : ℕ) (i : Fin (n + 3)) (x : FamilySpace n) : ℝ :=
  if i.val = 0 then x 0 + x 1 else x ⟨i.val + 1, by omega⟩

abbrev StatusConfiguration (n : ℕ) := (Fin (n + 3) → Option Bool) × Option Bool

/-- The set of family vectors `x` in which every recorded status agrees with the threshold rule
at `t` (individual `i` is a case iff `t ≤ familyLiability n i x`), and, when the second component
is recorded, at least one full sibling is affected (`some true`) or none is (`some false`);
`none` omits an observation. The second component can be used without any individual sibling
statuses. -/
noncomputable def statusEvent (n : ℕ) (t : ℝ) (c : StatusConfiguration n) :
    Set (FamilySpace n) :=
  {x | (∀ i, match c.1 i with
      | none => True
      | some true => caseInd (familyLiability n i) t x = 1
      | some false => caseInd (familyLiability n i) t x = 0) ∧
    (match c.2 with
      | none => True
      | some true => ∃ i : Fin n, t ≤ x ⟨i.val + 4, by omega⟩
      | some false => ∀ i : Fin n, x ⟨i.val + 4, by omega⟩ < t)}

noncomputable def observedStatuses (n : ℕ) (t : ℝ) (observed : Fin (n + 3) → Bool)
    (observeSiblingAggregate : Bool) (x : FamilySpace n) : StatusConfiguration n := by
  classical
  exact (fun i => if observed i then
      some (decide (caseInd (familyLiability n i) t x = 1)) else none,
    if observeSiblingAggregate then
      some (decide (∃ i : Fin n, t ≤ x ⟨i.val + 4, by omega⟩)) else none)

/-- The lookup table integrates offspring genetics against the truncated family Gaussian law.
Entries for zero-probability events have no posterior interpretation. -/
noncomputable def posteriorTable (n : ℕ) (h2 t : ℝ) (c : StatusConfiguration n) : ℝ :=
  ∫ x, x 1 ∂cond (familyLaw n h2) (statusEvent n t c)

/-- **Posterior mean genetic liability given observed case-control status and family history.**
For the Gaussian liability-threshold model with `0 < h2 < 1`, the posterior is the conditional
expectation of offspring genetics with respect to the observed binary statuses. It is obtained
by looking up their configuration in the truncated Gaussian integral table. Observation masks
are fixed; unobserved statuses impose no constraints. Any finite number of full siblings may
be included, individually or through the event that at least one is affected. With one sibling,
`familyCovariance 1 h2` is exactly the five-coordinate model of Methods, Equation 1.

Conditional expectations agree almost everywhere. The pointwise event-conditioned identity
is asserted only for configurations of positive probability. Measurability is the background
condition needed to interpret the random vector and its observed statuses. With no family
history the case and control means are respectively `h2 * φ(t) / K` and
`-h2 * φ(t) / (1 - K)`, and the status-only posterior is affine in the case indicator.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”) and
Methods (Equation 1), https://doi.org/10.1038/s41588-020-0613-6. -/
public theorem_wanted posterior_genetic_liability
    (n : ℕ) (h2 t : ℝ) (hh2_pos : 0 < h2) (hh2_lt_one : h2 < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → FamilySpace n) (hX : Measurable X) (hmodel : HasLaw X (familyLaw n h2) μ) :
    (familyCovariance n h2).PosSemidef ∧
    (∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] = familyCovariance n h2 i j) ∧
    HasLaw (fun ω => X ω 1) (gaussianReal 0 h2.toNNReal) μ ∧
    HasLaw (fun ω => X ω 0) (gaussianReal 0 (1 - h2).toNNReal) μ ∧
    IndepFun (fun ω => X ω 1) (fun ω => X ω 0) μ ∧
    (∀ i, HasLaw (fun ω => familyLiability n i (X ω)) (gaussianReal 0 1) μ) ∧
    μ.real {ω | t ≤ familyLiability n 0 (X ω)} = prevalence t ∧
    prevalence t = 1 - cdf (gaussianReal 0 1) t ∧
    (∀ (observed : Fin (n + 3) → Bool) (observeSiblingAggregate : Bool),
      condExp (MeasurableSpace.comap
        (fun ω => observedStatuses n t observed observeSiblingAggregate (X ω)) ⊤)
        μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => posteriorTable n h2 t
        (observedStatuses n t observed observeSiblingAggregate (X ω))) ∧
    (∀ c : StatusConfiguration n, μ (X ⁻¹' statusEvent n t c) ≠ 0 →
      IsProbabilityMeasure (cond μ (X ⁻¹' statusEvent n t c)) ∧
      (∫ ω, X ω 1 ∂cond μ (X ⁻¹' statusEvent n t c)) = posteriorTable n h2 t c) ∧
    (∫ ω, X ω 1 ∂cond μ {ω | t ≤ familyLiability n 0 (X ω)}) =
      h2 * thresholdDensity t / prevalence t ∧
    (∫ ω, X ω 1 ∂cond μ {ω | familyLiability n 0 (X ω) < t}) =
      -(h2 * thresholdDensity t) / (1 - prevalence t) ∧
    (condExp (MeasurableSpace.comap
      (caseInd (fun ω => familyLiability n 0 (X ω)) t) (borel ℝ))
      μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => -(h2 * thresholdDensity t) / (1 - prevalence t) +
        (h2 * thresholdDensity t / (prevalence t * (1 - prevalence t))) *
          caseInd (fun ω => familyLiability n 0 (X ω)) t ω)

end WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
