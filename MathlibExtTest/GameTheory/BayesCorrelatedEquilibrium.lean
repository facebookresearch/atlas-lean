/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesCorrelatedEquilibrium
public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Bayes correlated equilibrium

* With one state and the null information structure, in which each player has a single signal, a
  decision rule is a Bayes correlated equilibrium exactly when its distribution on action profiles
  is a correlated equilibrium, as Bergemann and Morris remark after their Definition 2.
* Aumann's correlated equilibrium of Chicken is therefore a Bayes correlated equilibrium.
* A two-state example with one player, who invests or not without information: recommending to
  invest always in the good state and with probability `1/2` in the bad state is obedient, and its
  outcome is a Bayes correlated equilibrium outcome; recommending to invest always is not obedient.
-/

@[expose] public section

open Finset MathlibExt.GameTheory.BayesCorrelatedEquilibrium
  MathlibExt.GameTheory.CorrelatedEquilibrium

namespace MathlibExtTest.GameTheory.BayesCorrelatedEquilibrium

/-- The null information structure: every player has a single signal. -/
def nullInfo (ι Θ : Type*) [Fintype ι] [DecidableEq ι] :
    InformationStructure ι (fun _ => Unit) Θ where
  signal _ _ := 1
  isDistribution_signal _ := ⟨fun _ => zero_le_one, by simp⟩

/-! ### One state and the null information structure -/

section Bridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
-- With one state, the prior is `1`.
theorem prior_unit (G : BasicGame ι A Unit) (θ : Unit) : G.prior θ = 1 := by
  simpa using G.sum_prior

-- With one state and the null information structure, the obedience sum of player `i` for the
-- action `aᵢ` and the deviation `aᵢ'` is minus the correlated-equilibrium sum of the switch from
-- `aᵢ` to `aᵢ'`, in the cost form `cost = -u`.
theorem obedience_sum_eq (G : BasicGame ι A Unit) (σ : DecisionRule ι A (fun _ => Unit) Unit)
    (i : ι) (tᵢ : Unit) (aᵢ aᵢ' : A i) :
    ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, (fun _ => Unit) j => t i = tᵢ),
      ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
        G.prior θ * (nullInfo ι Unit).signal θ t * σ.prob t θ a *
          (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) =
      -∑ s, σ.prob (fun _ => ()) () s * switchGain (fun i a => -G.utility i a ()) i aᵢ aᵢ' s := by
  rw [Fintype.sum_unique, filter_true_of_mem (fun t _ => Subsingleton.elim _ _), Fintype.sum_unique,
    sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [nullInfo, switchGain, mul_one]
  rw [prior_unit G default]
  split_ifs <;> ring

/-- With one state and the null information structure, a decision rule is a Bayes correlated
equilibrium if and only if its distribution on action profiles is a correlated equilibrium for the
costs `-u_i`. -/
theorem isBayesCorrelatedEquilibrium_iff_isCorrelatedEq (G : BasicGame ι A Unit)
    (σ : DecisionRule ι A (fun _ => Unit) Unit) :
    IsBayesCorrelatedEquilibrium G (nullInfo ι Unit) σ ↔
      IsCorrelatedEq (fun i a => -G.utility i a ()) (σ.prob (fun _ => ()) ()) 0 := by
  have hdist : MathlibExt.GameTheory.NoRegretDynamics.IsDistribution
      (σ.prob (fun _ => ()) ()) := σ.isDistribution_prob _ _
  constructor
  · intro h
    refine ⟨hdist, fun i j k => ?_⟩
    have := h i () j k
    rw [obedience_sum_eq] at this
    linarith
  · rintro ⟨-, h⟩ i tᵢ aᵢ aᵢ'
    rw [obedience_sum_eq]
    linarith [h i aᵢ aᵢ']

end Bridge

/-! ### Chicken -/

/-- Chicken (Hart 2005, Figure 3) with one state: the utilities are the negated costs
`chickenCost`. -/
noncomputable def chickenGame : BasicGame (Fin 2) (fun _ => Fin 2) Unit where
  utility i a _ := -chickenCost i a
  prior _ := 1
  prior_pos _ := one_pos
  sum_prior := by simp

/-- Aumann's correlated distribution `chickenCE` as a decision rule. -/
noncomputable def chickenRule : DecisionRule (Fin 2) (fun _ => Fin 2) (fun _ => Unit) Unit where
  prob _ _ := chickenCE
  isDistribution_prob _ _ := chickenCE_isCorrelatedEq.1

example : IsBayesCorrelatedEquilibrium chickenGame (nullInfo (Fin 2) Unit) chickenRule := by
  rw [isBayesCorrelatedEquilibrium_iff_isCorrelatedEq]
  simpa [chickenGame, chickenRule] using chickenCE_isCorrelatedEq

/-! ### Two states and one player -/

-- Sums over the action profiles of one player with actions `Bool`.
theorem sum_unit_bool (f : (Unit → Bool) → ℝ) :
    ∑ a, f a = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

/-- One player invests (`true`) or not (`false`). Investing pays `1` in the good state `true` and
`-2` in the bad state `false`, which have prior `1/2` each; not investing pays `0`. -/
noncomputable def investGame : BasicGame Unit (fun _ => Bool) Bool where
  utility _ a θ := if a () then (if θ then 1 else -2) else 0
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  sum_prior := by rw [Fintype.sum_bool]; norm_num

/-- Recommend to invest always in the good state and with probability `1/2` in the bad state. -/
noncomputable def halfRule : DecisionRule Unit (fun _ => Bool) (fun _ => Unit) Bool where
  prob _ θ a := if θ then (if a () then 1 else 0) else 1 / 2
  isDistribution_prob _ θ := by
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only
      cases θ
      · norm_num
      · simp only [ite_true]
        split_ifs <;> norm_num
    rw [sum_unit_bool]
    cases θ <;> norm_num

/-- Recommend to invest always. -/
noncomputable def alwaysRule : DecisionRule Unit (fun _ => Bool) (fun _ => Unit) Bool where
  prob _ _ a := if a () then 1 else 0
  isDistribution_prob _ _ := by
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    rw [sum_unit_bool]
    norm_num

-- The obedience sum of the one player in the investment game, written out.
theorem invest_obedience_sum (σ : DecisionRule Unit (fun _ => Bool) (fun _ => Unit) Bool)
    (aᵢ aᵢ' : Bool) :
    ∑ θ, ∑ t ∈ univ.filter (fun t : Unit → Unit => t () = ()),
      ∑ a ∈ univ.filter (fun a : Unit → Bool => a () = aᵢ),
        investGame.prior θ * (nullInfo Unit Bool).signal θ t * σ.prob t θ a *
          (investGame.utility () a θ - investGame.utility () (Function.update a () aᵢ') θ) =
      ∑ θ, 1 / 2 * σ.prob (fun _ => ()) θ (fun _ => aᵢ) *
        (investGame.utility () (fun _ => aᵢ) θ - investGame.utility () (fun _ => aᵢ') θ) := by
  refine sum_congr rfl fun θ _ => ?_
  rw [filter_true_of_mem (fun t _ => Subsingleton.elim _ _), Fintype.sum_unique, sum_filter,
    sum_unit_bool]
  cases aᵢ <;> cases aᵢ' <;> simp [investGame, nullInfo, Function.update]

theorem halfRule_isBayesCorrelatedEquilibrium :
    IsBayesCorrelatedEquilibrium investGame (nullInfo Unit Bool) halfRule := by
  intro i tᵢ aᵢ aᵢ'
  rw [Subsingleton.elim tᵢ (), Subsingleton.elim i ()]
  rw [invest_obedience_sum, Fintype.sum_bool]
  cases aᵢ <;> cases aᵢ' <;> norm_num [investGame, halfRule]

example : ¬ IsBayesCorrelatedEquilibrium investGame (nullInfo Unit Bool) alwaysRule := by
  intro h
  have := h () () true false
  rw [invest_obedience_sum, Fintype.sum_bool] at this
  norm_num [investGame, alwaysRule] at this

-- The outcome of `halfRule` invests with probability `1` in the good state and `1/2` in the bad
-- state, and it is a Bayes correlated equilibrium outcome.
example : halfRule.outcome (nullInfo Unit Bool) true (fun _ => true) = 1 ∧
    halfRule.outcome (nullInfo Unit Bool) false (fun _ => true) = 1 / 2 := by
  simp [DecisionRule.outcome, halfRule, nullInfo]

example : IsBayesCorrelatedEquilibriumOutcome investGame (nullInfo Unit Bool)
    (halfRule.outcome (nullInfo Unit Bool)) :=
  ⟨halfRule, halfRule_isBayesCorrelatedEquilibrium, rfl⟩

end MathlibExtTest.GameTheory.BayesCorrelatedEquilibrium
