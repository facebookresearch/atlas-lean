/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-state broadcast law with multiset observations

The root is uniform on three states. For correlation `λ`, each child keeps its
parent's state with probability `(1 + 2 * λ) / 3` and takes each other state with
probability `(1 - λ) / 3`, independently across children given the parent state.
The offspring count is fixed or Poisson. Observations are multisets of the
children's observations, and the reconstruction statistic is the expected total
variation of the root posterior from the uniform prior.
-/

open scoped BigOperators ENNReal NNReal

namespace WantedExt.Probability.ThreeStateBroadcast

/-- The three broadcast states. -/
public abbrev Spin := Fin 3

/-- Admissible correlations `-1 / 2 ≤ λ ≤ 1`, the range where the channel weights
are nonnegative. -/
public def Admissible (lam : ℝ) : Prop := -(1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1

/-- Broadcast weights from state `i` to state `j`: stay with probability
`(1 + 2 * λ) / 3`, move to each other state with probability `(1 - λ) / 3`. -/
public noncomputable def channelWeight (lam : ℝ) (i j : Spin) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

/-- The broadcast channel: the law of one child's state given the parent state. -/
public noncomputable def channel (lam : ℝ) (hlam : Admissible lam) (i : Spin) : PMF Spin :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (channelWeight lam i j)) (by
    have hnonneg : ∀ j, 0 ≤ channelWeight lam i j := by
      intro j
      unfold channelWeight
      split_ifs <;> dsimp [Admissible] at hlam <;> linarith [hlam.1, hlam.2]
    have hsum : ∑ j, channelWeight lam i j = 1 := by
      fin_cases i <;> simp [channelWeight, Fin.sum_univ_three] <;> ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg j), hsum, ENNReal.ofReal_one])

/-- Observations at depth `h`: the state at depth zero, otherwise the multiset of
the children's observations. An observation records the unordered truncated tree
and terminal states, not internal states. -/
public def Observation : ℕ → Type
  | 0 => Spin
  | n + 1 => Multiset (Observation n)

/-- Independent lists of draws from `p`: `n + 1` draws are one draw consed onto
`n` independent draws. -/
public noncomputable def iidList {α : Type} (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun x ↦ (iidList p n).map (List.cons x)

/-- The broadcast observation law given the root state. At depth zero it is the
state itself; at depth `ℓ + 1` the offspring count is drawn from `offspring`
(`PMF.pure b` for fixed branching), each child draws its state through the
channel and its observation independently given the parent, and the observation
is the multiset of the children's observations. -/
public noncomputable def observationLaw (lam : ℝ) (hlam : Admissible lam)
    (offspring : PMF ℕ) : (ℓ : ℕ) → Spin → PMF (Observation ℓ)
  | 0, i => PMF.pure i
  | ℓ + 1, i =>
      offspring.bind fun n ↦
        (iidList ((channel lam hlam i).bind (observationLaw lam hlam offspring ℓ)) n).map
          (fun xs ↦ (xs : Multiset (Observation ℓ)))

/-- Joint weight of root state `i` and observation `o`: the uniform `1 / 3` root
prior times the observation law. -/
public noncomputable def jointWeight (lam : ℝ) (hlam : Admissible lam)
    (offspring : PMF ℕ) (ℓ : ℕ) (i : Spin) (o : Observation ℓ) : ℝ≥0∞ :=
  (1 / 3 : ℝ≥0∞) * observationLaw lam hlam offspring ℓ i o

/-- Marginal weight of an observation: the joint weight summed over root states. -/
public noncomputable def marginalWeight (lam : ℝ) (hlam : Admissible lam)
    (offspring : PMF ℕ) (ℓ : ℕ) (o : Observation ℓ) : ℝ≥0∞ :=
  ∑ i, jointWeight lam hlam offspring ℓ i o

/-- Posterior of the root given an observation: the Bayes ratio of joint to
marginal weight. -/
public noncomputable def posterior (lam : ℝ) (hlam : Admissible lam)
    (offspring : PMF ℕ) (ℓ : ℕ) (o : Observation ℓ) (i : Spin) : ℝ :=
  (jointWeight lam hlam offspring ℓ i o / marginalWeight lam hlam offspring ℓ o).toReal

/-- Poisson weights of mean `rate`: count `k` has mass
`exp (-rate) * rate ^ k / k !`. -/
public noncomputable def poissonWeight (rate : ℝ) (count : ℕ) : ℝ :=
  Real.exp (-rate) * rate ^ count / (count.factorial : ℝ)

/-- Poisson offspring of mean `rate`: an independent `Poisson (rate)` branching
count. The source takes the mean in `ℝ≥0`. -/
public noncomputable def poissonPMF (rate : ℝ≥0) : PMF ℕ := by
  have hmass : HasSum (poissonWeight rate) 1 :=
    ProbabilityTheory.hasSum_one_poissonMeasure rate
  have hnn : ∀ count, 0 ≤ poissonWeight rate count := fun count ↦ by
    unfold poissonWeight
    positivity
  refine ⟨fun count ↦ ENNReal.ofReal (poissonWeight rate count), ?_⟩
  apply ENNReal.hasSum_coe.mpr
  rw [← Real.toNNReal_one]
  exact hmass.toNNReal hnn

/-- **The reconstruction statistic of the three-state broadcast model.** The root
is uniform on three states; each child keeps its parent's state with probability
`(1 + 2 * λ) / 3` and takes each other state with probability `(1 - λ) / 3`,
independently across children given the parent, for `-1 / 2 ≤ λ ≤ 1`. The
offspring count is fixed (`PMF.pure b`) or an independent Poisson variable of
mean `d` (`poissonPMF d`). The depth-zero observation is the state; deeper
observations are multisets of the children's observations. The statistic is the
expected total variation of the root posterior from the uniform prior: each
observation of positive marginal mass contributes its mass times half the `L1`
distance of the Bayes posterior from `(1 / 3, 1 / 3, 1 / 3)`; zero-mass
observations contribute zero regardless of the posterior convention. The intended
construction is `∑' o, (marginalWeight lam hlam offspring ℓ o).toReal *
((∑ i, |posterior lam hlam offspring ℓ o i - 1 / 3|) / 2)`.

Sources: [pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L11-L85)
and [pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L7-L96). -/
public noncomputable def_wanted reconstructionAdvantage (lam : ℝ) (hlam : Admissible lam)
    (offspring : PMF ℕ) (ℓ : ℕ) : ℝ

end WantedExt.Probability.ThreeStateBroadcast
