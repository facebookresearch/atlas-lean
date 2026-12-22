/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.Pi

/-!
# Income distribution and product quality: the model

The model of Fajgelbaum, Grossman and Helpman: consumers with heterogeneous incomes buy one unit
of a differentiated product, choosing its quality and variety under generalized extreme value
tastes, and spend the rest of their income on a homogeneous numeraire good; firms develop
varieties at a fixed cost and produce them at a constant unit cost. This module gives the
quality levels and their varieties, the utility, the generalized extreme value distribution of
tastes, Assumption 1, the nested-logit shares, the fraction of consumers who choose a variety,
the aggregate demand for a variety and its profit. That the fraction of consumers who choose a
variety is given by the nested-logit shares is the target statement
`nested_logit_choice_probability`.

## Implementation notes

* No declaration here encodes the following clauses of the model: firms set prices taking the
  aggregate sums in the nested-logit shares as given; entry at each quality level continues
  until profits are zero, with the number of producers of a quality treated as a continuous
  variable; the homogeneous good is produced competitively and the wage per unit of effective
  labor is one; and the taste vectors are distributed independently across individuals.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II, pp. 726–730.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Economics.QualityNestedLogit

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Quality levels.**
For a finite set of varieties `J` whose qualities are `quality : J → ℝ`, the set `Q` of quality
levels is the set of qualities of the varieties.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II, p. 727 (the finite set `Q` of quality levels). -/
noncomputable def qualityLevels (quality : J → ℝ) : Finset ℝ :=
  Finset.univ.image quality

/-- **Varieties of a quality.**
The set `J_q` of the varieties whose quality is `q`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, p. 727 (the set `J_q` of varieties with
quality `q`). -/
noncomputable def varietiesOf (quality : J → ℝ) (q : ℝ) : Finset J :=
  Finset.univ.filter fun j ↦ quality j = q

/-- **Utility.**
An individual who consumes `z` units of the homogeneous good and one unit of a variety of
quality `q`, which he evaluates idiosyncratically at `ε`, has utility `z * q + ε`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, (1), p. 727. -/
def utility (z q ε : ℝ) : ℝ :=
  z * q + ε

/-- **Distribution function of tastes.**
The generalized extreme value distribution function
`exp (-∑ q ∈ Q, (∑ j ∈ J_q, exp (-ε j / θ q)) ^ θ q)` of the vector `ε` of idiosyncratic
evaluations, with real powers.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, p. 728 (the distribution `G_ε`). -/
noncomputable def gevCDF (quality : J → ℝ) (θ : ℝ → ℝ) (ε : J → ℝ) : ℝ :=
  Real.exp (-∑ q ∈ qualityLevels quality,
    (∑ j ∈ varietiesOf quality q, Real.exp (-ε j / θ q)) ^ θ q)

/-- **Generalized extreme value tastes.**
`θ q ∈ (0, 1)` for every quality level `q`, and `μ` is a probability measure on the vectors of
idiosyncratic evaluations whose distribution function is `gevCDF quality θ`:
`μ {ε | ∀ j, ε j ≤ x j} = gevCDF quality θ x` for every `x`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, p. 728. -/
def IsGEV (quality : J → ℝ) (θ : ℝ → ℝ) (μ : Measure (J → ℝ)) : Prop :=
  (∀ q ∈ qualityLevels quality, θ q ∈ Set.Ioo (0 : ℝ) 1) ∧ IsProbabilityMeasure μ ∧
    ∀ x : J → ℝ, μ (Set.Iic x) = ENNReal.ofReal (gevCDF quality θ x)

/-- **Assumption 1.**
`θ q` is strictly increasing in the quality level `q`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, Assumption 1, p. 729. -/
def AssumptionOne (quality : J → ℝ) (θ : ℝ → ℝ) : Prop :=
  StrictMonoOn θ (qualityLevels quality : Set ℝ)

/-- **Affordability.**
Every income in the support of the income distribution `G` is at least the price of every
variety: every individual can afford one unit of any variety.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II, p. 727. -/
def CanAffordEveryVariety (G : Measure ℝ) (p : J → ℝ) : Prop :=
  ∀ᵐ y ∂G, ∀ j, p j ≤ y

/-- **Share of a variety within its quality.**
`ρ_{j|q} = exp (-p j * q / θ q) / ∑ l ∈ J_q, exp (-q * p l / θ q)` for the quality `q` of `j`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, (3), p. 729. -/
noncomputable def withinQualityShare (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ) (j : J) : ℝ :=
  Real.exp (-p j * quality j / θ (quality j)) /
    ∑ l ∈ varietiesOf quality (quality j), Real.exp (-quality j * p l / θ (quality j))

/-- **Share of a quality at an income.**
`ρ_q(y) = (∑ j ∈ J_q, exp ((y - p j) * q / θ q)) ^ θ q /
∑ ω ∈ Q, (∑ j ∈ J_ω, exp ((y - p j) * ω / θ ω)) ^ θ ω`, with real powers.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, (4), p. 729. -/
noncomputable def qualityShare (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ) (y q : ℝ) : ℝ :=
  (∑ j ∈ varietiesOf quality q, Real.exp ((y - p j) * q / θ q)) ^ θ q /
    ∑ ω ∈ qualityLevels quality,
      (∑ j ∈ varietiesOf quality ω, Real.exp ((y - p j) * ω / θ ω)) ^ θ ω

/-- **Share of a variety at an income.**
`ρ_j(y) = ρ_{j|q} * ρ_q(y)` for the quality `q` of `j`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, (2), p. 729. -/
noncomputable def varietyShare (quality : J → ℝ) (θ : ℝ → ℝ) (p : J → ℝ) (y : ℝ) (j : J) :
    ℝ :=
  withinQualityShare quality θ p j * qualityShare quality θ p y (quality j)

/-- **Fraction of individuals who choose a variety.**
Under the distribution `μ` of tastes, the probability that, for an individual with income `y`,
variety `j` gives a strictly higher utility `utility (y - p l) (quality l) (ε l)` than every
other variety `l`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, p. 728 (the individual chooses the quality and
variety that maximize `(y - p_j) q + ε_j`). -/
noncomputable def choiceProbability (μ : Measure (J → ℝ)) (quality : J → ℝ) (p : J → ℝ)
    (y : ℝ) (j : J) : ℝ≥0∞ :=
  μ {ε | ∀ l ≠ j, utility (y - p l) (quality l) (ε l) < utility (y - p j) (quality j) (ε j)}

/-- **Aggregate demand for a variety.**
`d_j = N * E[ρ_j(y)]` for a mass `N` of individuals and the income distribution `G`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.B, p. 730. -/
noncomputable def aggregateDemand (G : Measure ℝ) (N : ℝ) (quality : J → ℝ) (θ : ℝ → ℝ)
    (p : J → ℝ) (j : J) : ℝ :=
  N * ∫ y, varietyShare quality θ p y j ∂G

/-- **Profit of a variety.**
`π_j = d_j * (p j - c q) - f q` for the quality `q` of `j`, the unit labor requirement `c` and
the fixed labor requirement `f` of each quality level.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.B, p. 730. -/
noncomputable def profit (G : Measure ℝ) (N : ℝ) (quality : J → ℝ) (θ : ℝ → ℝ)
    (c f : ℝ → ℝ) (p : J → ℝ) (j : J) : ℝ :=
  aggregateDemand G N quality θ p j * (p j - c (quality j)) - f (quality j)

end Economics.QualityNestedLogit
