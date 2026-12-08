/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

/-- Probability of a path with `T` transitions under a deterministic stationary policy. -/
noncomputable def pathProbability {S A : Type*} (M : MDP S A ℝ) (π : S → A)
    {T : ℕ} (p : Fin (T + 1) → S) : ℝ :=
  ∏ j : Fin T, M.prob (p j.castSucc) (π (p j.castSucc)) (p j.succ)

/-- Average of the state payoff means at the first `T` states, excluding the terminal state. -/
noncomputable def pathAveragePayoff {S : Type*} (R : S → ℝ) {T : ℕ}
    (p : Fin (T + 1) → S) : ℝ :=
  (∑ j : Fin T, R (p j.castSucc)) / (T : ℝ)

/-- Expected `T`-step average payoff, summing over paths that start at `i`. -/
noncomputable def expectedAveragePayoff {S A : Type*} [Fintype S] (M : MDP S A ℝ)
    (R : S → ℝ) (π : S → A) (i : S) (T : ℕ) : ℝ := by
  classical
  exact ∑ p : Fin (T + 1) → S,
    if p 0 = i then pathProbability M π p * pathAveragePayoff R p else 0

/-- Ergodicity in the finite unichain sense: the induced chain has a unique stationary
probability distribution. Transient states and periodic recurrent classes are allowed. -/
def ErgodicPolicy {S A : Type*} [Fintype S] (M : MDP S A ℝ) (π : S → A) : Prop :=
  ∃! μ : S → ℝ,
    (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      ∀ j, ∑ i, μ i * M.prob i (π i) j = μ j

/-- **Epsilon-return mixing time.** For a finite MDP with nonempty state and action sets,
stochastic transitions, bounded state payoff means in `[0, Rmax]`, and positive tolerance
`ε > 0`, supply the asymptotic return `U` of each ergodic policy, its least positive horizon
`mixingTime` after which every later expected average payoff from every state is within `ε`
of `U`, the class `policies T` of ergodic policies with mixing time at most `T`, and its
largest asymptotic return `optimum T`. The optimum is absent (`none`) exactly when the class
is empty; otherwise it is an attained maximum (`some u` with `IsGreatest`). The limit is
independent of the start state, in particular when every policy is ergodic (a unichain MDP).

Only the payoff means `R` enter this definition; the source's payoff distributions and
variance bound are not Lean inputs (the variance bound is used for sampling estimates).
`hReward` identifies these state means with the prerequisite MDP's state-and-action reward
field. Ergodicity means a unique stationary distribution, without requiring irreducibility
or aperiodicity. The one-sided adversarial variant for stochastic games is a separate
notion, spelled out on the fixed-sum stochastic game page; this declaration does not
state it.

Source: M. Kearns and S. Singh, “Near-Optimal Reinforcement Learning in Polynomial Time”,
Machine Learning 49 (2002), 209–232, Definitions 1–6, Sections 2–3, pp. 211–215,
doi:10.1023/A:1017984413808. -/
def_wanted epsilon_return_mixing_time {S A : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic)
    (R : S → ℝ) (Rmax : ℝ) (hReward : ∀ i a, M.reward i a = R i)
    (hBounds : ∀ i, 0 ≤ R i ∧ R i ≤ Rmax) (ε : ℝ) (hε : 0 < ε) :
    Σ U : {π : S → A // ErgodicPolicy M π} → ℝ,
      Σ mixingTime : {π : S → A // ErgodicPolicy M π} → ℕ,
        Σ policies : ℕ → Set (S → A),
          {optimum : ℕ → Option ℝ //
            (∀ (π : {π : S → A // ErgodicPolicy M π}) (i : S),
              Tendsto (fun T => expectedAveragePayoff M R π.val i T) atTop (𝓝 (U π))) ∧
            (∀ π : {π : S → A // ErgodicPolicy M π},
              IsLeast {T : ℕ | 0 < T ∧ ∀ (i : S) (T' : ℕ), T ≤ T' →
                |expectedAveragePayoff M R π.val i T' - U π| ≤ ε} (mixingTime π)) ∧
            (∀ (T : ℕ) (π : S → A), π ∈ policies T ↔
              ∃ hπ : ErgodicPolicy M π, mixingTime ⟨π, hπ⟩ ≤ T) ∧
            (∀ T : ℕ, (optimum T = none ↔ policies T = ∅) ∧
              ∀ u : ℝ, optimum T = some u ↔
                IsGreatest {v : ℝ | ∃ π : {π : S → A // ErgodicPolicy M π},
                  π.val ∈ policies T ∧ U π = v} u)}

end Cslib.Algorithms.Lean.MarkovDecision
