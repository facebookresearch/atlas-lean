/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazard
public import Mathlib.Topology.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for screening with moral hazard under limited liability

* A binary-output model with one type and two efforts: under the contract paying `1/2` on
  success, high effort gives the agent `1/4` and low effort `1/8`, so the contract and high effort
  form a mechanism, which offers a single contract, is bounded, and gives the agent a nonnegative
  payoff, as every mechanism does.
* With two outputs every family of output distributions is multiplicatively separable, with
  `h = (1, -1)`, as Gottlieb and Moreira note after their Definition 1; in the binary model the
  agent's and the principal's gains from switching effort match the two effort-switch formulas.
* A family with three outputs that is not ordered in terms of incentives, and so not
  multiplicatively separable: the contract `(1, 2, 0)` and the zero contract give the same
  incentive to move from the uniform distribution to `(1/2, 1/4, 1/4)`, but not to
  `(1/4, 1/2, 1/4)`.
-/

@[expose] public section

open Finset Domains.Economics.ScreeningMoralHazard

namespace DomainsTest.Economics.ScreeningMoralHazard

/-! ### A binary-output model -/

/-- One type, efforts `false` (low) and `true` (high), failure `0` and success `1`: success has
probability `1/4` under low effort and `3/4` under high effort, which costs `1/8`. -/
noncomputable def binaryModel : Model Unit Bool 2 where
  output := ![0, 1]
  output_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  prob _ e := if e then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
  prob_nonneg _ e i := by
    cases e <;> fin_cases i <;> norm_num
  sum_prob _ e := by
    cases e <;> simp [Fin.sum_univ_two] <;> norm_num
  cost _ e := if e then 1 / 8 else 0
  continuous_prob _ _ := continuous_of_discreteTopology
  continuous_cost _ := continuous_of_discreteTopology
  exists_cost_nonpos _ := ⟨false, by simp⟩

-- The contract that pays `1/2` on success.
noncomputable def bonus : Fin 2 → ℝ := ![0, 1 / 2]

example : binaryModel.agentPayoff () true bonus = 1 / 4 := by
  simp [Model.agentPayoff, binaryModel, bonus, Fin.sum_univ_two]
  norm_num

example : binaryModel.agentPayoff () false bonus = 1 / 8 := by
  simp [Model.agentPayoff, binaryModel, bonus, Fin.sum_univ_two]
  norm_num

-- The contract `bonus` with high effort is a mechanism.
noncomputable def bonusMechanism : Mechanism binaryModel where
  contract _ := bonus
  effort _ := true
  limitedLiability _ i := by
    fin_cases i <;> norm_num [bonus]
  incentiveCompatible _ _ e' := by
    cases e' <;> simp [Model.agentPayoff, binaryModel, bonus, Fin.sum_univ_two]
    norm_num

example : bonusMechanism.OffersSingleContract bonus := fun _ => rfl

example : bonusMechanism.IsBounded :=
  ⟨1, fun _ i => by fin_cases i <;> norm_num [bonusMechanism, bonus]⟩

-- Every mechanism gives the agent a nonnegative payoff.
example (m : Mechanism binaryModel) :
    0 ≤ binaryModel.agentPayoff () (m.effort ()) (m.contract ()) :=
  m.agentPayoff_nonneg ()

/-! ### Two outputs: multiplicative separability and the effort-switch formulas -/

-- With two outputs, every family of probability vectors is multiplicatively separable.
theorem multiplicativelySeparable_of_two {Θ E : Type*} (p : Θ → E → Fin 2 → ℝ)
    (hp : ∀ θ e, ∑ i, p θ e i = 1) : MultiplicativelySeparable p := by
  refine ⟨![1, -1], fun e θ => -p θ e 0, fun e e' θ i => ?_⟩
  have h1 := hp θ e
  have h2 := hp θ e'
  rw [Fin.sum_univ_two] at h1 h2
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, mul_one]
    ring
  · simp
    linarith

-- The separability identity of the binary model, with `h = (1, -1)` and `I(e, θ) = -p^θ_{e,1}`.
theorem binaryModel_ms (e e' : Bool) (θ : Unit) (i : Fin 2) :
    binaryModel.prob θ e i - binaryModel.prob θ e' i =
      ((fun e θ => -binaryModel.prob θ e 0) e' θ - (fun e θ => -binaryModel.prob θ e 0) e θ) *
        (![1, -1] : Fin 2 → ℝ) i := by
  cases e <;> cases e' <;> fin_cases i <;> simp [binaryModel] <;> norm_num

-- The agent gains `1/8` by switching from low to high effort under `bonus`, as the formula
-- `-[I(e, θ) - I(ẽ, θ)] ∑_i h_i w_i + c^θ_ẽ - c^θ_e` gives.
example :
    binaryModel.agentPayoff () true bonus - binaryModel.agentPayoff () false bonus = 1 / 8 := by
  rw [binaryModel.agentPayoff_sub_agentPayoff binaryModel_ms]
  simp [binaryModel, bonus, Fin.sum_univ_two]
  norm_num

-- The principal gains `1/4` from the switch: `-[I(e, θ) - I(ẽ, θ)] ∑_i h_i (x_i - w_i)`.
example : binaryModel.principalPayoff () true bonus -
    binaryModel.principalPayoff () false bonus = 1 / 4 := by
  rw [binaryModel.principalPayoff_sub_principalPayoff binaryModel_ms]
  simp [binaryModel, bonus, Fin.sum_univ_two]
  norm_num

/-! ### Three outputs: a family that is not ordered in terms of incentives -/

-- One type and three efforts: the uniform distribution, `(1/2, 1/4, 1/4)` and `(1/4, 1/2, 1/4)`.
noncomputable def threeOutputs : Unit → Fin 3 → Fin 3 → ℝ := fun _ e =>
  match e with
  | 0 => ![1 / 3, 1 / 3, 1 / 3]
  | 1 => ![1 / 2, 1 / 4, 1 / 4]
  | 2 => ![1 / 4, 1 / 2, 1 / 4]

theorem not_orderedInIncentives_threeOutputs : ¬ OrderedInIncentives threeOutputs := by
  intro h
  have hne : threeOutputs () 1 ≠ threeOutputs () 0 := by
    intro h'
    have := congrFun h' 0
    norm_num [threeOutputs] at this
  have heq := h ![1, 2, 0] 0 (fun i => by fin_cases i <;> norm_num) (fun _ => le_rfl) () 1 0 hne
    (by simp [paymentGain, threeOutputs, Fin.sum_univ_three]; norm_num) () 2 0
  simp [paymentGain, threeOutputs, Fin.sum_univ_three] at heq
  norm_num at heq

example : ¬ MultiplicativelySeparable threeOutputs := by
  rw [multiplicativelySeparable_iff_orderedInIncentives]
  exact not_orderedInIncentives_threeOutputs

end DomainsTest.Economics.ScreeningMoralHazard
