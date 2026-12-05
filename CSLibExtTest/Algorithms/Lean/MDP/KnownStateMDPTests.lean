/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.KnownStateMDP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regressions for the known-state MDP -/

namespace Cslib.Algorithms.Lean.MarkovDecision.KnownStateMDPTests

/-! ## A three-state chain and its induced MDP on two states -/

-- A chain on `0, 1, 2` with one action. State `0` moves to `0, 1, 2` with probabilities
-- `1/2, 1/4, 1/4`, state `1` to `1, 2` with `1/2, 1/2`, and `2` is absorbing. The rewards are
-- `1, 2` and a parameter `r₂`.
private noncomputable def chain (r₂ : ℝ) : MDP (Fin 3) Unit ℝ where
  reward x _ := ![1, 2, r₂] x
  prob x _ y := ![![1 / 2, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2], ![0, 0, 1]] x y

private theorem chain_stochastic (r₂ : ℝ) : (chain r₂).Stochastic := by
  constructor
  · intro x a y
    fin_cases x <;> fin_cases y <;> norm_num [chain]
  · intro x a
    fin_cases x <;> norm_num [chain, Fin.sum_univ_three]

-- The set `S = {0, 1}` and its two states.
private def known : Finset (Fin 3) := {0, 1}

private abbrev s0 : known := ⟨0, by decide⟩

private abbrev s1 : known := ⟨1, by decide⟩

private theorem compl_known : knownᶜ = {2} := by decide

private theorem sum_known {β : Type*} [AddCommMonoid β] (f : known → β) :
    ∑ j, f j = f s0 + f s1 := by
  have h : (Finset.univ : Finset known) = {s0, s1} := by decide
  rw [h, Finset.sum_pair (by decide)]

-- The transitions of `M_S` from `0`: `1/2` to `0`, `1/4` to `1` and `1/4 = P(0, 2)` to `s₀`.
example : ((chain 4).inducedOn known).prob (some s0) () (some s0) = 1 / 2 := by
  norm_num [chain]

example : ((chain 4).inducedOn known).prob (some s0) () (some s1) = 1 / 4 := by
  norm_num [chain]

example : ((chain 4).inducedOn known).prob (some s0) () none = 1 / 4 := by
  rw [MDP.inducedOn_prob_some_none, compl_known, Finset.sum_singleton]
  norm_num [chain]

-- From `1`: nothing to `0`, `1/2` to `1` and `1/2` to `s₀`; `s₀` stays put.
example : ((chain 4).inducedOn known).prob (some s1) () (some s0) = 0 := by
  norm_num [chain]

example : ((chain 4).inducedOn known).prob (some s1) () (some s1) = 1 / 2 := by
  norm_num [chain]

example : ((chain 4).inducedOn known).prob (some s1) () none = 1 / 2 := by
  rw [MDP.inducedOn_prob_some_none, compl_known, Finset.sum_singleton]
  norm_num [chain]

example : ((chain 4).inducedOn known).prob none () none = 1 := rfl

example : ((chain 4).inducedOn known).prob none () (some s0) = 0 := rfl

example : ((chain 4).inducedOn known).prob none () (some s1) = 0 := rfl

-- The rewards: those of the chain on `S`, and `0` at `s₀`, whatever `r₂` is.
example : ((chain 4).inducedOn known).reward (some s0) () = 1 := by
  norm_num [chain]

example : ((chain 4).inducedOn known).reward (some s1) () = 2 := by
  norm_num [chain]

example (r₂ : ℝ) : ((chain r₂).inducedOn known).reward none () = 0 := rfl

-- Each row of `M_S` sums to `1`, computed entry by entry.
example (o : Option known) : ∑ o', ((chain 4).inducedOn known).prob o () o' = 1 := by
  rcases o with _ | ⟨x, hx⟩
  · simp [Fintype.sum_option]
  · have hx' : x = 0 ∨ x = 1 := by simpa [known] using hx
    rw [Fintype.sum_option, sum_known, MDP.inducedOn_prob_some_none, compl_known,
      Finset.sum_singleton]
    rcases hx' with rfl | rfl <;> norm_num [chain]

-- So `M_S` is stochastic, as `MDP.Stochastic.inducedOn` gives for every set of states.
example (r₂ : ℝ) : ((chain r₂).inducedOn known).Stochastic :=
  (chain_stochastic r₂).inducedOn known

/-! ## Known states -/

-- One action, executed `7, 5, 2` times from `0, 1, 2`: with threshold `5` the known states are
-- `S = {0, 1}`, with `6` only `0`, and with `0` all three.
example : knownStates (fun x (_ : Unit) => ![7, 5, 2] x) 5 = known := by decide

example : knownStates (fun x (_ : Unit) => ![7, 5, 2] x) 6 = {0} := by decide

example : knownStates (fun x (_ : Unit) => ![7, 5, 2] x) 0 = Finset.univ := knownStates_zero

-- Two actions: a state is known only once each action has reached the threshold. State `1` ran
-- `true` 9 times but `false` only 3 times, and state `2` never ran `true`.
example : knownStates (fun x (a : Bool) => if a then ![7, 9, 0] x else ![5, 3, 8] x) 5 = {0} := by
  decide

-- Two more executions of `false` from `1` make it known.
example : knownStates (fun x (a : Bool) => if a then ![7, 9, 0] x else ![5, 5, 8] x) 5 =
    {0, 1} := by
  decide

-- Known states stay known when the counts grow and the threshold drops: here `{0}` and `{0, 1}`.
example : knownStates (fun x (a : Bool) => if a then ![7, 9, 0] x else ![5, 3, 8] x) 5 ⊆
    knownStates (fun x (a : Bool) => if a then ![7, 9, 0] x else ![5, 5, 8] x) 4 :=
  knownStates_mono (by norm_num) fun x a => by fin_cases x <;> cases a <;> decide

example : knownStates (fun x (a : Bool) => if a then ![7, 9, 0] x else ![5, 5, 8] x) 4 =
    {0, 1} := by
  decide

/-! ## Two-step returns -/

-- The policy that plays the one action after every history, in the chain and in `M_S`.
private noncomputable abbrev play : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set Unit)) :=
  HistoryPolicy.ofStationary fun _ => ()

private noncomputable abbrev playS :
    HistoryPolicy (fun _ : Option known => (Set.univ : Set Unit)) :=
  HistoryPolicy.ofStationary fun _ => ()

-- The two agree after the histories that stay in `S`.
private theorem play_agrees (t : ℕ) (h : History known Unit t) :
    playS.actionLaw t (History.mapStates some t h) =
      play.actionLaw t (History.mapStates Subtype.val t h) :=
  HistoryPolicy.ofStationary_agrees (fun _ => rfl) t h

private theorem chain_mass (r₂ : ℝ) (x : Fin 3) (a : Unit) (y : Fin 3) :
    (HistoryPolicy.law (chain r₂) (chain_stochastic r₂) play 0 1
      ((x, a, y) : Fin 3 × (Unit × Fin 3))).toReal =
      if x = 0 then (chain r₂).prob x a y else 0 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply]
  by_cases hx : x = 0 <;>
    simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, History.last, hx]

private theorem chainS_mass (r₂ : ℝ) (x : Option known) (a : Unit) (y : Option known) :
    (HistoryPolicy.law ((chain r₂).inducedOn known) ((chain_stochastic r₂).inducedOn known) playS
      (some s0) 1 ((x, a, y) : Option known × (Unit × Option known))).toReal =
      if x = some s0 then ((chain r₂).inducedOn known).prob x a y else 0 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply]
  by_cases hx : x = some s0 <;>
    simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, History.last, hx]

-- The two-step undiscounted return of the chain from `0` is `1 + (1/2 · 1 + 1/4 · 2 + 1/4 · r₂)`.
private theorem chain_value (r₂ : ℝ) :
    HistoryPolicy.truncatedDiscountedValue (chain r₂) (chain_stochastic r₂) play 0 1 2 =
      2 + r₂ / 4 := by
  change (∑ p : (Fin 3 × (Unit × Fin 3)) × (Unit × Fin 3),
    (HistoryPolicy.law (chain r₂) (chain_stochastic r₂) play 0 2 p).toReal *
      History.discountedReturn (chain r₂) 1 2 p) = 2 + r₂ / 4
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_unique]
  simp only [HistoryPolicy.law_toReal_apply_succ (chain r₂) (chain_stochastic r₂) play 0 1]
  simp only [chain_mass r₂]
  norm_num [chain, History.discountedReturn, History.last]
  ring

-- In `M_S` the step to `2` leads to `s₀`, which pays `0`: the return is `1 + (1/2 · 1 + 1/4 · 2)`.
private theorem chainS_value (r₂ : ℝ) :
    HistoryPolicy.truncatedDiscountedValue ((chain r₂).inducedOn known)
      ((chain_stochastic r₂).inducedOn known) playS (some s0) 1 2 = 2 := by
  change (∑ p : (Option known × (Unit × Option known)) × (Unit × Option known),
    (HistoryPolicy.law ((chain r₂).inducedOn known) ((chain_stochastic r₂).inducedOn known) playS
      (some s0) 2 p).toReal * History.discountedReturn ((chain r₂).inducedOn known) 1 2 p) = 2
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, sum_known, Fintype.sum_unique]
  simp only [HistoryPolicy.law_toReal_apply_succ ((chain r₂).inducedOn known)
    ((chain_stochastic r₂).inducedOn known) playS (some s0) 1]
  simp only [chainS_mass r₂]
  norm_num [MDP.inducedOn_prob_some_none, compl_known, chain, History.discountedReturn,
    History.last]

-- With `r₂ = 4` the bound of the lemma is strict: `2 < 3`, and for the average returns
-- `2 / 2 < 3 / 2`.
example : HistoryPolicy.truncatedDiscountedValue ((chain 4).inducedOn known)
      ((chain_stochastic 4).inducedOn known) playS (some s0) 1 2 <
    HistoryPolicy.truncatedDiscountedValue (chain 4) (chain_stochastic 4) play 0 1 2 := by
  rw [chainS_value, chain_value]
  norm_num

example : HistoryPolicy.truncatedDiscountedValue ((chain 4).inducedOn known)
      ((chain_stochastic 4).inducedOn known) playS (some s0) 1 2 / (2 : ℕ) = 1 ∧
    HistoryPolicy.truncatedDiscountedValue (chain 4) (chain_stochastic 4) play 0 1 2 / (2 : ℕ) =
      3 / 2 := by
  rw [chainS_value, chain_value]
  norm_num

-- The lemma applies to this pair of policies, for every discount `γ ≥ 0`.
example (γ : ℝ) (hγ : 0 ≤ γ) (T : ℕ) :
    HistoryPolicy.truncatedDiscountedValue ((chain 4).inducedOn known)
        ((chain_stochastic 4).inducedOn known) playS (some s0) γ T ≤
      HistoryPolicy.truncatedDiscountedValue (chain 4) (chain_stochastic 4) play 0 γ T :=
  (HistoryPolicy.inducedOn_return_le (chain_stochastic 4)
    (fun x _ => by fin_cases x <;> norm_num [chain]) play_agrees s0 T).1 γ hγ

-- With `r₂ = 0` the reward lost at `2` is `0`, and the two returns are equal.
example : HistoryPolicy.truncatedDiscountedValue ((chain 0).inducedOn known)
      ((chain_stochastic 0).inducedOn known) playS (some s0) 1 2 =
    HistoryPolicy.truncatedDiscountedValue (chain 0) (chain_stochastic 0) play 0 1 2 := by
  rw [chainS_value, chain_value]
  norm_num

-- With the negative reward `r₂ = -8` the bound fails: the return in `M_S` is `2` and that in the
-- chain is `0`. So the lemma needs nonnegative rewards.
example : HistoryPolicy.truncatedDiscountedValue (chain (-8)) (chain_stochastic (-8)) play 0 1 2 <
    HistoryPolicy.truncatedDiscountedValue ((chain (-8)).inducedOn known)
      ((chain_stochastic (-8)).inducedOn known) playS (some s0) 1 2 := by
  rw [chainS_value, chain_value]
  norm_num

/-! ## Policies of `M` in `M_S` -/

-- A stationary deterministic policy `σ` with two actions, played in `M_S` as `σ` on `S` and as
-- `σ 2` at `s₀`: the lemma bounds its return in `M_S` by its return in `M`.
example (M : MDP (Fin 3) Bool ℝ) (hM : M.Stochastic) (hr : ∀ x a, 0 ≤ M.reward x a)
    (σ : Fin 3 → Bool) (i : known) (T : ℕ) :
    HistoryPolicy.truncatedDiscountedValue (M.inducedOn known) (hM.inducedOn known)
        (HistoryPolicy.ofStationary fun o : Option known => o.elim (σ 2) fun j => σ j) (some i)
        1 T ≤
      HistoryPolicy.truncatedDiscountedValue M hM (HistoryPolicy.ofStationary σ) i 1 T :=
  (HistoryPolicy.inducedOn_return_le hM hr (HistoryPolicy.ofStationary_agrees fun _ => rfl) i
    T).1 1 zero_le_one

-- Every policy of the chain, relabelled along the map sending `s₀` to `2`, is a policy of `M_S`
-- that agrees with it after the histories that stay in `S`.
example {available : Fin 3 → Set Unit} (π : HistoryPolicy available) (t : ℕ)
    (h : History known Unit t) :
    (π.comap fun o : Option known => o.elim 2 Subtype.val).actionLaw t
        (History.mapStates some t h) =
      π.actionLaw t (History.mapStates Subtype.val t h) :=
  HistoryPolicy.comap_agrees π (fun _ => rfl) t h

-- Every policy of `M_S`, relabelled along the map sending `2` to `s₀`, is a policy of the chain
-- with which it agrees after the histories that stay in `S`.
example {available' : Option known → Set Unit} (π' : HistoryPolicy available') (t : ℕ)
    (h : History known Unit t) :
    π'.actionLaw t (History.mapStates some t h) =
      (π'.comap fun x : Fin 3 => if hx : x ∈ known then some ⟨x, hx⟩ else none).actionLaw t
        (History.mapStates Subtype.val t h) :=
  HistoryPolicy.agrees_comap π' (fun i => by simp) t h

end Cslib.Algorithms.Lean.MarkovDecision.KnownStateMDPTests
