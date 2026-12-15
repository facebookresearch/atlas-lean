/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AggregativeGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for aggregative games

Two duopolies whose firms `0` and `1` choose quantities `q_i ∈ [0, 1]`, with a parameter
`t ∈ [0, 1]` and the total quantity `Q = q_0 + q_1` as the aggregate:

* the Cournot duopoly with price `1 - Q` and unit cost `t`, so that
  `Π_i(q_i, Q, t) = q_i (1 - Q) - t q_i`. At `t = 0` the quantities `q_0 = q_1 = 1/3` form an
  equilibrium, also a Nash equilibrium of the strategic game at `t = 0`, so `2/3` is an
  equilibrium aggregate. Each firm's backward reply to the aggregate `2/3` is `1/3`, and the
  aggregate backward reply to `2/3` is `2/3`; firm `0`'s backward reply to the aggregate `2` is
  empty. The game has strategic substitutes.
* the duopoly with `Π_i(q_i, Q, t) = q_i Q`, whose payoffs have increasing differences, so that it
  does not have strategic substitutes.
-/

namespace MathlibExtTest.GameTheory.AggregativeGame

open MathlibExt.GameTheory Finset

-- A duopoly with quantities and parameters in `[0, 1]`, the total quantity as the aggregate and
-- reduced payoffs `P i`, continuous in all their arguments.
noncomputable def duopoly (P : Fin 2 → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) → ℝ)
    (hP : ∀ i, Continuous fun p : (Fin 1 → ℝ) × ℝ × (Fin 1 → ℝ) => P i p.1 p.2.1 p.2.2) :
    AggregativeGame (Fin 2) 1 1 where
  S _ := Set.Icc 0 1
  T := Set.Icc 0 1
  H := id
  h _ x := x 0
  reducedPayoff := P
  strictMono_H := strictMono_id
  monotone_h _ _ _ hxy := hxy 0
  isCompact_pi := isCompact_univ_pi fun _ => isCompact_Icc
  continuousOn_aggregator := by
    have hf : Continuous fun s : Fin 2 → Fin 1 → ℝ => ∑ j, s j 0 := by fun_prop
    exact hf.continuousOn
  upperSemicontinuousOn_payoff i := by
    have hf : Continuous fun p : (Fin 2 → Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        (p.1 i, ∑ j, p.1 j 0, p.2) := by fun_prop
    exact ((hP i).comp hf).continuousOn.upperSemicontinuousOn
  continuousOn_payoff i x _ := by
    have hf : Continuous fun p : (Fin 2 → Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        (x, ∑ j, Function.update p.1 i x j 0, p.2) := by fun_prop
    exact ((hP i).comp hf).continuousOn

-- The Cournot duopoly with price `1 - Q` and unit cost `t`.
noncomputable def cournot : AggregativeGame (Fin 2) 1 1 :=
  duopoly (fun _ x Q t => x 0 * (1 - Q) - t 0 * x 0) fun _ => by fun_prop

-- The duopoly's inner functions `h_i(q_i) = q_i` are strictly increasing.
theorem cournot_hasStrictlyIncreasingInner : cournot.HasStrictlyIncreasingInner := by
  intro i x y hxy
  change x 0 < y 0
  refine lt_of_le_of_ne (hxy.le 0) fun h => hxy.ne ?_
  funext k
  rw [Subsingleton.elim k 0, h]

-- The duopoly with `Π_i(q_i, Q, t) = q_i Q`.
noncomputable def complements : AggregativeGame (Fin 2) 1 1 :=
  duopoly (fun _ x Q _ => x 0 * Q) fun _ => by fun_prop

-- The parameter `t = 0` of the Cournot duopoly.
noncomputable def zeroCost : cournot.T :=
  ⟨0, show (0 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, fun _ => zero_le_one⟩⟩

-- The profile in which both firms produce `1/3`.
noncomputable def third : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 3

theorem third_mem (i : Fin 2) : third i ∈ cournot.S i :=
  show third i ∈ Set.Icc 0 1 from ⟨fun _ => by norm_num [third], fun _ => by norm_num [third]⟩

theorem cournot_isEquilibrium : cournot.IsEquilibrium zeroCost third := by
  intro i
  refine ⟨third_mem i, fun x _ => ?_⟩
  fin_cases i <;>
    simp [cournot, duopoly, zeroCost, third, AggregativeGame.aggregator, Fin.sum_univ_two,
      Function.update_apply] <;>
    nlinarith [sq_nonneg (x 0 - 1 / 3)]

theorem cournot_isNash :
    (cournot.toStrategicGame zeroCost fun i => ⟨third i, third_mem i⟩).IsNash
      fun i => ⟨third i, third_mem i⟩ :=
  (cournot.isNash_toStrategicGame_iff zeroCost _ _).2 cournot_isEquilibrium

theorem cournot_isEquilibriumAggregate : cournot.IsEquilibriumAggregate zeroCost (2 / 3) :=
  ⟨third, cournot_isEquilibrium, by
    simp [cournot, duopoly, third, AggregativeGame.aggregator]; norm_num⟩

theorem cournot_mem_aggregateBackwardReply :
    (2 / 3 : ℝ) ∈ cournot.aggregateBackwardReply (2 / 3) zeroCost :=
  (cournot.isEquilibriumAggregate_iff_mem_aggregateBackwardReply zeroCost _).1
    cournot_isEquilibriumAggregate

theorem cournot_backwardReply (i : Fin 2) :
    cournot.backwardReply i (2 / 3) zeroCost = {fun _ => 1 / 3} := by
  ext x
  simp only [AggregativeGame.backwardReply, AggregativeGame.reducedBestReply, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, z, hz, -, -, hmax⟩
    have hz' : z = 2 / 3 := hz
    subst hz'
    have hx0 : 0 ≤ x 0 := hx.1 0
    have hx1 : x 0 ≤ 1 := hx.2 0
    have key := hmax (fun _ => (1 / 3 + x 0) / 2)
      ⟨fun _ => by simp only [Pi.zero_apply]; linarith,
        fun _ => by simp only [Pi.one_apply]; linarith⟩
    simp only [cournot, duopoly, zeroCost, id, Pi.zero_apply, zero_mul, sub_zero] at key
    have hsq : (x 0 - 1 / 3) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have hx' : x 0 = 1 / 3 := by
      have := pow_eq_zero_iff two_ne_zero |>.1 hsq
      linarith
    funext k
    rw [Subsingleton.elim k 0, hx']
  · rintro rfl
    refine ⟨third_mem i, 2 / 3, rfl, third_mem i, ⟨third, fun j _ => third_mem j, ?_⟩,
      fun x' _ => ?_⟩
    · rw [sum_erase_eq_sub (mem_univ i)]
      simp [cournot, duopoly, third]
      norm_num
    · simp only [cournot, duopoly, zeroCost, id, Pi.zero_apply, zero_mul, sub_zero]
      nlinarith [sq_nonneg (x' 0 - 1 / 3)]

-- No firm's backward reply to the aggregate `2` is a best reply: `2` needs both firms at `1`, and
-- a firm's best reply to the other's `1` is `0`.
theorem cournot_backwardReply_two : cournot.backwardReply 0 2 zeroCost = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, z, hz, -, ⟨s, hs, hsum⟩, hmax⟩
  have hz' : z = 2 := hz
  subst hz'
  have hx1 : x 0 ≤ 1 := hx.2 0
  have hs1 : s 1 0 ≤ 1 := (hs 1 (by decide)).2 0
  have hsum' : s 1 0 = 2 - x 0 := by
    simpa [cournot, duopoly, sum_erase_eq_sub, Fin.sum_univ_two] using hsum
  have key := hmax 0 (show (0 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, fun _ => zero_le_one⟩)
  simp only [cournot, duopoly, zeroCost, id, Pi.zero_apply, zero_mul, sub_zero] at key
  nlinarith

theorem cournot_aggregateBackwardReply :
    cournot.aggregateBackwardReply (2 / 3) zeroCost = {2 / 3} := by
  ext q
  simp only [AggregativeGame.aggregateBackwardReply, cournot_backwardReply, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [AggregativeGame.aggregator, cournot, duopoly, id, Fin.sum_univ_two, hs 0, hs 1]
    norm_num
  · rintro rfl
    exact ⟨third, fun _ => rfl, by
      simp [cournot, duopoly, third, AggregativeGame.aggregator]; norm_num⟩

theorem cournot_hasStrategicSubstitutes :
    HasStrategicSubstitutes cournot.S cournot.T cournot.payoff := by
  refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    exact ⟨le_sup_of_le_left ha.1, sup_le ha.2 hb.2⟩
  · intro a ha b hb
    exact ⟨le_inf ha.1 hb.1, inf_le_left.trans ha.2⟩
  · intro i t _ s _ x _ x' _
    rcases le_total (x 0) (x' 0) with hle | hle
    · have h₁ : x ⊔ x' = x' := by
        funext k
        rw [Subsingleton.elim k 0]
        exact max_eq_right hle
      have h₂ : x ⊓ x' = x := by
        funext k
        rw [Subsingleton.elim k 0]
        exact min_eq_left hle
      rw [h₁, h₂]
    · have h₁ : x ⊔ x' = x := by
        funext k
        rw [Subsingleton.elim k 0]
        exact max_eq_left hle
      have h₂ : x ⊓ x' = x' := by
        funext k
        rw [Subsingleton.elim k 0]
        exact min_eq_right hle
      rw [h₁, h₂, sub_self, sub_self]
  · intro i t _ x _ x' _ hxx' s _ s' _ hss'
    have hle : x' 0 ≤ x 0 := hxx'.le 0
    have hY : ∑ j ∈ univ.erase i, s j 0 ≤ ∑ j ∈ univ.erase i, s' j 0 :=
      sum_le_sum fun j hj => hss' j (ne_of_mem_erase hj) 0
    simp only [AggregativeGame.payoff_update]
    simp only [cournot, duopoly, id]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hY)]

theorem not_hasStrategicSubstitutes_complements :
    ¬ HasStrategicSubstitutes complements.S complements.T complements.payoff := by
  rintro ⟨-, -, h⟩
  have hT : (0 : Fin 1 → ℝ) ∈ complements.T :=
    show (0 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, fun _ => zero_le_one⟩
  have hx : (1 : Fin 1 → ℝ) ∈ complements.S 0 :=
    show (1 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨fun _ => zero_le_one, le_rfl⟩
  have hx' : (0 : Fin 1 → ℝ) ∈ complements.S 0 :=
    show (0 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, fun _ => zero_le_one⟩
  have hs : (0 : Fin 2 → Fin 1 → ℝ) ∈ Set.univ.pi complements.S := fun _ _ =>
    show (0 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, fun _ => zero_le_one⟩
  have hs' : (1 : Fin 2 → Fin 1 → ℝ) ∈ Set.univ.pi complements.S := fun _ _ =>
    show (1 : Fin 1 → ℝ) ∈ Set.Icc 0 1 from ⟨fun _ => zero_le_one, le_rfl⟩
  have hlt : (0 : Fin 1 → ℝ) < 1 := Pi.lt_def.2 ⟨fun _ => zero_le_one, 0, zero_lt_one⟩
  have key := h 0 0 hT 1 hx 0 hx' hlt 0 hs 1 hs' fun _ _ _ => zero_le_one
  simp [complements, duopoly, AggregativeGame.payoff, AggregativeGame.aggregator,
    Fin.sum_univ_two, Function.update_apply] at key

end MathlibExtTest.GameTheory.AggregativeGame
