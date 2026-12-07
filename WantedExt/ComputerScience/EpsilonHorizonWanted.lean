/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

/-- Expected discounted return over stages `0, …, T - 1`, using the policy's
finite-history trajectory laws through `HistoryPolicy.expectedReward`. -/
noncomputable def HistoryPolicy.truncatedValue {S A : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (i : S) (γ : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t * HistoryPolicy.expectedReward M hM π i t

/-- The epsilon-horizon time for reward bound `Rmax` and discount `γ`, with zero
horizon when the bound on the entire discounted return is already at most `ε`. -/
noncomputable def epsilonTruncationHorizonTime (Rmax γ ε : ℝ) : ℝ :=
  if Rmax ≤ ε * (1 - γ) then 0
  else (1 - γ)⁻¹ * Real.log (Rmax / (ε * (1 - γ)))

/-- **Epsilon-horizon time truncation.** In a stochastic finite MDP with state payoff
means `R i` in `[0, Rmax]`, discount `0 ≤ γ < 1`, and `ε > 0`, every policy's expected
return over its first `T` steps is at most its infinite-horizon return and is within
`ε` below it whenever `T ≥ epsilonTruncationHorizonTime Rmax γ ε`. The infinite-horizon return
`HistoryPolicy.discountedValue` is the limit of these finite-horizon expectations.
When `Rmax ≤ ε * (1 - γ)`, the horizon condition is `T ≥ 0`.

States and actions are finite, as in the sources' finite-MDP setting; decidable state
equality is used by the trajectory-law API. Policies may randomize and depend on the
entire observed history. The hypothesis `hmean` identifies the MDP's reward with the
state payoff mean, independently of the chosen action.

Sources: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial
Time", Machine Learning 49 (2002), Lemma 2 and equations (9)–(14), Section 4,
pp. 215–216, doi:10.1023/A:1017984413808; A. L. Strehl, L. Li and M. L. Littman,
"Reinforcement Learning in Finite MDPs: PAC Analysis", JMLR 10 (2009), proof of
Theorem 10, p. 2428, https://jmlr.org/papers/volume10/strehl09a/strehl09a.pdf. -/
public theorem_wanted HistoryPolicy.discountedValue_truncation {S A : Type u}
    [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic)
    (R : S → ℝ) (Rmax γ ε : ℝ) (hmean : ∀ i a, M.reward i a = R i)
    (hR0 : ∀ i, 0 ≤ R i) (hRmax : ∀ i, R i ≤ Rmax)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (T : ℕ)
    (hT : epsilonTruncationHorizonTime Rmax γ ε ≤ (T : ℝ)) :
    ∀ i : S,
      Tendsto (fun n : ℕ => HistoryPolicy.truncatedValue M hM π i γ n) atTop
        (𝓝 (HistoryPolicy.discountedValue M hM π i γ)) ∧
      HistoryPolicy.truncatedValue M hM π i γ T ≤
        HistoryPolicy.discountedValue M hM π i γ ∧
      HistoryPolicy.discountedValue M hM π i γ ≤
        HistoryPolicy.truncatedValue M hM π i γ T + ε

end Cslib.Algorithms.Lean.MarkovDecision
