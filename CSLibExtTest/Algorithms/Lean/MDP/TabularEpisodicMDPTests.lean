/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Tests for tabular episodic Markov decision processes

* The trajectory law of a one-stage process gives the sequence `(x, y)` the mass
  `P_0(y | x, π_0(x))`, and the value of a policy over one stage is the reward it collects.
* A two-stage process on two states and two actions whose stages differ: at stage `0`, action
  `true` earns `0` and moves to the state `true`, action `false` earns `1 / 4` and moves to a
  uniformly drawn state; at stage `1` the state `true` earns `1`. The policy that always plays
  `false` has value `3 / 4` at stage `0`, the optimal value at stage `0` is `1`, the optimal
  action values at stage `0` are `1` for `true` and `3 / 4` for `false`, and every policy that
  plays `true` at stage `0` is optimal at every stage; `exists_value_eq_optimalValue` gives an
  optimal policy too. The process is not stationary.
* A process with the same reward and kernel at every stage is stationary, and its optimal values
  are the finite-horizon values of the Markov decision process of its stages.
* With a state, a stage and no action there is no policy: the optimal value is `0`, and so is the
  supremum over the empty set of actions in the Bellman optimality recursion.
* With all rewards equal to `1`, every value is `H - h`: the upper bound of `value_bellman` is
  attained.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TabularEpisodicMDPTest

open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

/-! ## One stage: the trajectory law and the value -/

/-- One stage on two states and one action: from every state, the next state is `true` with
probability `1`, and the reward is `1` in the state `true` and `0` otherwise. -/
noncomputable def oneStage : CountableEpisodicMDP Bool Unit 1 where
  reward _ x _ := if x then 1 else 0
  reward_mem_Icc _ x _ := by cases x <;> simp
  trans _ _ _ := PMF.pure true

/-- The trajectory law over the one stage gives `(x, y)` the mass `P_0(y | x, π_0(x))`. -/
example (π : Fin 1 → Bool → Unit) (x y : Bool) :
    oneStage.trajectoryLaw π 1 0 rfl x (Fin.cons x fun _ => y) =
      oneStage.trans 0 x (π 0 x) y := by
  simp only [CountableEpisodicMDP.trajectoryLaw, PMF.bind_apply, PMF.pure_map, PMF.pure_apply]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    have : (Fin.cons x fun _ => y : Fin 2 → Bool) ≠ Fin.cons x fun _ => z := fun h =>
      hz (by simpa using (congrFun h 1).symm)
    simp [this]

/-- Over one stage, the value of a policy is the reward of the first state. -/
example (π : Fin 1 → Bool → Unit) (x : Bool) :
    oneStage.value π 0 x = if x then 1 else 0 := by
  have h := ((oneStage.value_bellman π).2.1 0 x).trans ((oneStage.value_bellman π).1 0 x (π 0 x))
  rw [show (Fin.succ 0 : Fin 2) = Fin.last 1 from rfl] at h
  simp only [(oneStage.value_bellman π).2.2.1, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-! ## Two stages with stage-dependent rewards and kernels -/

/-- Two stages on two states and two actions. At stage `0`, action `true` earns `0` and moves to
`true`, and action `false` earns `1 / 4` and moves to a uniformly drawn state. At stage `1`, the
state `true` earns `1` and the state `false` earns `0`, whatever the action, and the next state
is drawn as at stage `0`. -/
noncomputable def twoStage : CountableEpisodicMDP Bool Bool 2 where
  reward h x a := if (h : ℕ) = 0 then (if a then 0 else 1 / 4) else (if x then 1 else 0)
  reward_mem_Icc h x a := by split_ifs <;> norm_num
  trans _ _ a := if a then PMF.pure true else PMF.uniformFintype Bool

lemma twoStage_reward_zero (x a : Bool) : twoStage.reward 0 x a = if a then 0 else 1 / 4 := rfl

lemma twoStage_reward_one (x a : Bool) : twoStage.reward 1 x a = if x then 1 else 0 := rfl

lemma twoStage_trans_toReal (h : Fin 2) (x a y : Bool) :
    (twoStage.trans h x a y).toReal = if a then (if y then 1 else 0) else 1 / 2 := by
  cases a <;> cases y <;> simp [twoStage, PMF.pure_apply]

/-- The value at stage `1` of every policy is the reward of the state. -/
lemma twoStage_value_one (π : Fin 2 → Bool → Bool) (x : Bool) :
    twoStage.value π 1 x = if x then 1 else 0 := by
  have h := ((twoStage.value_bellman π).2.1 1 x).trans ((twoStage.value_bellman π).1 1 x (π 1 x))
  rw [show (Fin.succ 1 : Fin 3) = Fin.last 2 from rfl] at h
  simp only [(twoStage.value_bellman π).2.2.1, mul_zero, Finset.sum_const_zero, add_zero,
    twoStage_reward_one] at h
  exact h

/-- The action value at stage `0` of every policy: `1` for `true` and `3 / 4` for `false`. -/
lemma twoStage_actionValue_zero (π : Fin 2 → Bool → Bool) (x a : Bool) :
    twoStage.actionValue π 0 x a = if a then 1 else 3 / 4 := by
  rw [(twoStage.value_bellman π).1 0 x a]
  simp only [twoStage_reward_zero, twoStage_trans_toReal, Fintype.sum_bool]
  rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, twoStage_value_one, twoStage_value_one]
  cases a <;> norm_num

/-- The policy that always plays `false` has value `3 / 4` at stage `0`. -/
example (x : Bool) : twoStage.value (fun _ _ => false) 0 x = 3 / 4 := by
  rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, (twoStage.value_bellman _).2.1,
    twoStage_actionValue_zero]
  rfl

/-- The optimal value at stage `1` is the reward of the state. -/
lemma twoStage_optimalValue_one (x : Bool) :
    twoStage.optimalValue 1 x = if x then 1 else 0 := by
  simp [CountableEpisodicMDP.optimalValue, twoStage_value_one]

lemma twoStage_optimalValue_two (x : Bool) : twoStage.optimalValue 2 x = 0 :=
  twoStage.optimalValue_bellman.1 x

/-- The optimal action values at stage `0` are `1` for `true` and `3 / 4` for `false`. -/
lemma twoStage_optimalActionValue_zero (x a : Bool) :
    twoStage.optimalActionValue 0 x a = if a then 1 else 3 / 4 := by
  rw [twoStage.optimalValue_bellman.2.1 0 x a]
  simp only [twoStage_reward_zero, twoStage_trans_toReal, Fintype.sum_bool]
  rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, twoStage_optimalValue_one,
    twoStage_optimalValue_one]
  cases a <;> norm_num

/-- The optimal value at stage `0` is `1`, the larger optimal action value. -/
example (x : Bool) : twoStage.optimalValue 0 x = 1 := by
  rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, twoStage.optimalValue_bellman.2.2.1]
  simp only [twoStage_optimalActionValue_zero]
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · cases a <;> norm_num
  · exact le_ciSup_of_le (Finite.bddAbove_range _) true (by simp)

/-- Every policy that plays `true` at stage `0` is greedy for `Q^⋆` at every stage, hence optimal
at every stage and state. -/
example (π : Fin 2 → Bool → Bool) (hπ : ∀ x, π 0 x = true) (h : Fin 3) (x : Bool) :
    twoStage.value π h x = twoStage.optimalValue h x := by
  refine twoStage.optimalValue_bellman.2.2.2 π (fun h' x' a => ?_) h x
  rcases Fin.exists_fin_two.mp ⟨h', rfl⟩ with rfl | rfl
  · simp only [twoStage_optimalActionValue_zero, hπ]
    cases a <;> norm_num
  · rw [twoStage.optimalValue_bellman.2.1, twoStage.optimalValue_bellman.2.1]
    simp [twoStage_reward_one, twoStage_optimalValue_two]

/-- Some policy is optimal at every stage and state. -/
example : ∃ π : Fin 2 → Bool → Bool, ∀ h x, twoStage.value π h x = twoStage.optimalValue h x :=
  twoStage.exists_value_eq_optimalValue

/-- The two stages have different rewards, so the process is not stationary. -/
example : ¬ twoStage.IsStationary := by
  rw [CountableEpisodicMDP.isStationary_iff]
  intro hs
  have := congrFun (congrFun (hs 0 1).2 false) false
  norm_num [twoStage_reward_zero, twoStage_reward_one] at this

/-! ## A stationary process -/

/-- The same reward and kernel at each of `H` stages. -/
noncomputable def repeated (H : ℕ) : CountableEpisodicMDP Bool Bool H where
  reward _ x _ := if x then 1 else 0
  reward_mem_Icc _ x _ := by cases x <;> simp
  trans _ _ a := if a then PMF.pure true else PMF.uniformFintype Bool

example (H : ℕ) : (repeated H).IsStationary :=
  (CountableEpisodicMDP.isStationary_iff _).2 fun _ _ => ⟨rfl, rfl⟩

/-- Its optimal values are the undiscounted finite-horizon values of the Markov decision process
of its stages, with `H - h` steps left at stage `h`. -/
example (H : ℕ) (h : Fin (H + 1)) (x : Bool) :
    (repeated H).optimalValue h x =
      FiniteHorizon.finiteHorizonValue
        (MDP.ofPMF (fun (x : Bool) (_ : Bool) => if x then 1 else 0)
          fun (_ : Bool) (a : Bool) => if a then PMF.pure true else PMF.uniformFintype Bool)
        1 (H - h) x :=
  (repeated H).optimalValue_eq_finiteHorizonValue (fun _ => rfl) h x

/-! ## No action -/

/-- One state, one stage and no action. -/
noncomputable def noAction : CountableEpisodicMDP Unit Empty 1 where
  reward _ _ a := a.elim
  reward_mem_Icc _ _ a := a.elim
  trans _ _ a := a.elim

/-- There is no policy, so the optimal value at stage `0` is `0`, and so is the supremum over the
empty set of actions in the Bellman optimality recursion. -/
example : noAction.optimalValue 0 () = 0 ∧ ⨆ a, noAction.optimalActionValue 0 () a = 0 :=
  ⟨by simp [CountableEpisodicMDP.optimalValue], by simp⟩

/-! ## The upper bound is attained -/

/-- Reward `1` everywhere. -/
noncomputable def allOnes (H : ℕ) : CountableEpisodicMDP Bool Bool H where
  reward _ _ _ := 1
  reward_mem_Icc _ _ _ := by simp
  trans _ _ _ := PMF.pure true

/-- With every reward equal to `1`, the value of every policy at stage `h` is `H - h`. -/
example (H : ℕ) (π : Fin H → Bool → Bool) (h : Fin (H + 1)) (x : Bool) :
    (allOnes H).value π h x = H - h := by
  induction h using Fin.reverseInduction generalizing x with
  | last => simp [(CountableEpisodicMDP.value_bellman _ π).2.2.1]
  | cast h ih =>
    rw [((allOnes H).value_bellman π).2.1, ((allOnes H).value_bellman π).1]
    simp only [ih, Fin.val_succ, Fin.val_castSucc]
    rw [← Finset.sum_mul, show ∑ y, ((allOnes H).trans h x (π h x) y).toReal = 1 by
      simp [allOnes, PMF.pure_apply]]
    simp only [allOnes]
    push_cast
    ring

end Cslib.Algorithms.Lean.MarkovDecision.TabularEpisodicMDPTest
