/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Batteries.Util.ProofWanted

open scoped ENNReal NNReal
open MeasureTheory

namespace MathlibExt.Analysis.MongeMinimizersForMultimarginalCoulombTransportWanted

noncomputable section

/-- The ambient Euclidean space for a `d`-dimensional Coulomb problem. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An ordered configuration of `N` points in `d`-dimensional Euclidean space. -/
abbrev Configuration (N d : ℕ) := Fin N → Point d

/-- The extended Coulomb cost, with value `∞` when two coordinates collide. -/
def coulombCost {N d : ℕ} (x : Configuration N d) : ℝ≥0∞ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i < j then (ENNReal.ofReal (dist (x i) (x j)))⁻¹ else 0

/-- The total Coulomb cost of a transport plan. -/
def coulombEnergy {N d : ℕ} (γ : Measure (Configuration N d)) : ℝ≥0∞ :=
  ∫⁻ x, coulombCost x ∂γ

/-- A probability measure on configurations whose every coordinate marginal is `μ`. -/
def IsEqualMarginalCoupling {N d : ℕ} (μ : Measure (Point d))
    (γ : Measure (Configuration N d)) : Prop :=
  γ Set.univ = 1 ∧
    ∀ i : Fin N, Measure.map (fun x : Configuration N d => x i) γ = μ

/-- A coupling is of Monge type when it is the pushforward of the first marginal
by a measurable configuration map whose first coordinate is the input point. -/
def IsMongePlan {N d : ℕ} (hN : 0 < N) (μ : Measure (Point d))
    (γ : Measure (Configuration N d)) : Prop :=
  ∃ F : Point d → Configuration N d,
    Measurable F ∧
      (∀ x : Point d, F x ⟨0, hN⟩ = x) ∧
        Measure.map F μ = γ

/-- A feasible equal-marginal plan attaining no larger Coulomb energy than any
other feasible equal-marginal plan. -/
def IsCoulombMinimizer {N d : ℕ} (μ : Measure (Point d))
    (γ : Measure (Configuration N d)) : Prop :=
  IsEqualMarginalCoupling μ γ ∧
    ∀ η : Measure (Configuration N d),
      IsEqualMarginalCoupling μ η → coulombEnergy γ ≤ coulombEnergy η

/-- The Monge ansatz for the equal-marginal multimarginal Coulomb problem, as a statement: for
every `N ≥ 2`, every `d > 0` and every probability measure `μ` on `ℝᵈ` absolutely continuous with
respect to Lebesgue measure, some equal-marginal coupling `γ` with all marginals `μ` minimizes
`coulombEnergy` among such couplings and is a Monge plan. -/
def statement : Prop :=
  ∀ (N d : ℕ) (hN : 2 ≤ N),
      0 < d →
      ∀ μ : Measure (Point d),
        μ Set.univ = 1 →
        μ ≪ (volume : Measure (Point d)) →
        ∃ γ : Measure (Configuration N d),
          IsCoulombMinimizer μ γ ∧ IsMongePlan (lt_of_lt_of_le Nat.zero_lt_two hN) μ γ

end

/--
The negation of `statement`, as a statement: not for every `N ≥ 2`, every `d > 0` and every
probability measure `μ` on `ℝᵈ` absolutely continuous with respect to Lebesgue measure is there a
coupling `γ` that is a Coulomb minimizer (`IsCoulombMinimizer μ γ`: a probability measure on
`Fin N → ℝᵈ` with every coordinate marginal `μ` whose energy `∫⁻ x, ∑ i < j, ‖x i - x j‖⁻¹ ∂γ`, with
value `∞` at collisions, is at most that of every such coupling) and a Monge plan (`IsMongePlan`:
`γ` is the pushforward of `μ` by a measurable map `F` with `F x 0 = x`).

Colombo and Stra (2016, §1; accepted manuscript) write of this Monge problem that "existence of
optimal maps in (M) is largely open; it is understood only with N = 2 marginals in any dimension n
and in dimension n = 1 with any number N of marginals", citing Cotar, Friesecke and Klüppelberg
(2013) and Colombo, De Pascale and Di Marino (2015) respectively. OpenAI's preprint "A
counterexample to the Monge ansatz for the three-marginal Coulomb cost" (OpenAI Math Release, 25
September 2026; unrefereed) claims in its abstract a smooth compactly supported probability density
on ℝ³ "for which the three-marginal Coulomb transport minimum is not attained by any pair of
measure-preserving Borel maps".

Source: M. Colombo and F. Stra, Counterexamples in multimarginal optimal transport with Coulomb cost
and spherically symmetric data, Math. Models Methods Appl. Sci. 26(6) (2016), 1025–1049, §1,
https://doi.org/10.1142/S021820251650024X (quoted from the accepted manuscript, §1); C. Cotar, G.
Friesecke and C. Klüppelberg, Density functional theory and optimal transportation with Coulomb
cost, Comm. Pure Appl. Math. 66(4) (2013), 548–599, https://doi.org/10.1002/cpa.21437; M. Colombo,
L. De Pascale and S. Di Marino, Multimarginal optimal transport maps for one-dimensional repulsive
costs, Canad. J. Math. 67(2) (2015), 350–368, https://doi.org/10.4153/CJM-2014-011-x.
-/
theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.MongeMinimizersForMultimarginalCoulombTransportWanted
