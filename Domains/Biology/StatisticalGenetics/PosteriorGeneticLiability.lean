/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Posterior genetic liability in the liability-threshold family model

The Gaussian liability-threshold model of an offspring, its two parents and `n` full siblings:
the family covariance and law, the liabilities, the events of observed case-control status
configurations, and the lookup table of posterior mean offspring genetic liability.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price, "Liability
threshold modeling of case-control status and family history of disease increases association
power", Nature Genetics 52 (2020), 541–547, Methods (Equation 1).
-/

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

end WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
