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

/-- The general equal-marginal multimarginal Coulomb problem admits a Monge-type
minimizer for every positive-dimensional absolutely continuous probability marginal. -/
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
Claimed not to hold (unrefereed): Target: for every N >= 2, d > 0 and every absolutely continuous probability
measure mu on R^d there is a Coulomb-optimal equal-marginal coupling that is a Monge plan
(pushforward of mu by a measurable map whose first coordinate is the identity). The theorem
gives N = 3, d = 3 and a smooth compactly supported density for which the Kantorovich minimum is
finite and attained but every pair of measure-preserving Borel maps has strictly larger cost; a
Monge-type minimizer would give such a pair attaining the minimum, so the target fails. Cost
functions agree (sum of inverse pairwise distances, infinite on collisions). After the adequacy
decision the existing target still fails at N = 3, d = 3 for the OpenAI density (smooth,
compactly supported, hence absolutely continuous and regular in any reading): a Monge-type
minimizer would give measure-preserving maps T2, T3 with graphCost = kantorovichValue,
contradicting the Lean-checked NoMongeOptimizer. Three independent replays accept the solution.
This records only the registered targets as reported, unrefereed. Retained companion definitions
are not promoted to proved or wanted assertions; no external proof was replayed or imported by
this migration. Source: OpenAI, "A counterexample to the Monge ansatz for the three-marginal
Coulomb cost" (preprint, 25 Sep 2026; family 373),
https://github.com/openai/math/blob/main/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf;
cert-machine (GitHub account carlostoledo1891, C. Toledo; third party, no OpenAI affiliation
stated), independent replay of ComparatorChallenges/CoulombCounterexample.json; cert-machine
(Comparator replay, run 38017370880),
https://github.com/carlostoledo1891/cert-machine/blob/3e3937cd5e4a4cacd451447c4ed8033eb0340521/corpus/openai-math/kernel-runs/38017370880/CoulombCounterexample.json;
MathVet (T. Virk; self-described independent, pre-referee statement-fidelity reviewer of AI Lean
formalizations, no lab affiliation or funding), independent replay of
ComparatorChallenges/CoulombCounterexample.json,
https://github.com/mathvet/mathvet/blob/main/reviews/openai-math/evidence/cloud/CoulombCounterexample.comparator.txt;
Corpus replay in GitHub repo nealmcb/openai-math-lean-tooling (third party), independent replay
of CoulombCounterexample,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
MathVet statement-fidelity review, https://github.com/mathvet/mathvet; OpenAI Aftermath wiki
page,
https://openai-aftermath.mathnt.net/index.php?title=The_Monge_ansatz_for_the_three-marginal_Coulomb_cost.
Moved from `OpenConjectures/Analysis/MongeMinimizersForMultimarginalCoulombTransport`.
-/
theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.MongeMinimizersForMultimarginalCoulombTransportWanted
