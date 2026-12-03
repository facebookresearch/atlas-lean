/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.InterdependentSecurityEquilibria

/-! Tests for equilibria, Pigouvian taxation and tipping in interdependent security games. -/

namespace MathlibExtTest.GameTheory.InterdependentSecurityEquilibria

open MathlibExt.GameTheory MathlibExt.GameTheory.InterdependentSecurity
open scoped NNReal

noncomputable section

private def oneTenth : Set.Icc (0 : ℝ) 1 := ⟨1 / 10, by constructor <;> norm_num⟩
private def oneFifth : Set.Icc (0 : ℝ) 1 := ⟨1 / 5, by constructor <;> norm_num⟩
private def oneHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private def certain : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
private def never : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩

/-! ### Two identical agents

Cost 95, loss 1000, direct-loss probability 1/10 and transmission probability 1/5: the
thresholds are `p L π₁ = 80` and `p L = 100`, the range where both extreme profiles are
equilibria. -/

-- Both all-invest and none-invest are Nash equilibria, by the symmetric clause.
example : (interdependentSecurityGame (ι := Fin 2) (fun _ => 95) (fun _ => 1000)
      (fun _ => oneTenth) (fun _ _ => oneFifth)).IsNash (fun _ => true) ∧
    (interdependentSecurityGame (ι := Fin 2) (fun _ => 95) (fun _ => 1000)
      (fun _ => oneTenth) (fun _ _ => oneFifth)).IsNash (fun _ => false) := by
  obtain ⟨-, -, -, -, h5, -⟩ := equilibria_pigouvianTaxation_tipping (ι := Fin 2)
    (fun _ => 95) (fun _ => 1000) (fun _ => oneTenth) (fun _ _ => oneFifth)
  refine ((h5 95 1000 oneTenth oneFifth).2 ⟨0⟩).mpr ⟨?_, ?_⟩ <;> norm_num [oneTenth, oneFifth]

-- With a cost of 101, above `p L = 100`, all-invest is no longer an equilibrium: by the
-- best-response clause, agent 0 would need `101 ≤ p L`.
example : ¬ (interdependentSecurityGame (ι := Fin 2) (fun _ => 101) (fun _ => 1000)
      (fun _ => oneTenth) (fun _ _ => oneFifth)).IsNash (fun _ => true) := by
  obtain ⟨h1, -⟩ := equilibria_pigouvianTaxation_tipping (ι := Fin 2)
    (fun _ => 101) (fun _ => 1000) (fun _ => oneTenth) (fun _ _ => oneFifth)
  intro h
  have h0 := (h1 0 (fun _ => true)).mp (h 0)
  simp only [noContagionProb, ite_true, Finset.prod_const_one, mul_one] at h0
  norm_num [oneTenth] at h0

-- At the all-unprotected profile, each agent escapes contagion with probability 4/5, and
-- `p L (4/5) = 80 < 95`: the best response is not to invest.
example : bestResponse (ι := Fin 2) (fun _ => 95) (fun _ => 1000) (fun _ => oneTenth)
    (fun _ _ => oneFifth) (fun _ => false) = fun _ => false := by
  funext i
  have hcard : (Finset.univ.erase i).card = 1 := by simp [Finset.card_erase_of_mem]
  simp only [bestResponse, noContagionProb, Bool.false_eq_true, ite_false, Finset.prod_const,
    hcard, decide_eq_false_iff_not, not_le]
  norm_num [oneTenth, oneFifth]

/-! ### A three-agent cascade

Loss 20, direct-loss probability 1 and transmission probability 1/2, with costs 4, 8 and 18.
Agent 0 invests even if no one else does; once it does, agent 1 follows, and then agent 2. The
best-response iteration needs all `card (Fin 3) = 3` rounds. -/

private def cascadeCost : Fin 3 → ℝ≥0 := ![4, 8, 18]

private theorem erase_zero : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
private theorem erase_one : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
private theorem erase_two : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

private theorem cascade_ncp_zero (s : Fin 3 → Bool) :
    noContagionProb (fun _ _ => oneHalf) 0 s =
      (if s 1 then 1 else 1 - 1 / 2) * (if s 2 then 1 else 1 - 1 / 2) := by
  rw [noContagionProb, erase_zero, Finset.prod_pair (by decide)]
  rfl

private theorem cascade_ncp_one (s : Fin 3 → Bool) :
    noContagionProb (fun _ _ => oneHalf) 1 s =
      (if s 0 then 1 else 1 - 1 / 2) * (if s 2 then 1 else 1 - 1 / 2) := by
  rw [noContagionProb, erase_one, Finset.prod_pair (by decide)]
  rfl

private theorem cascade_ncp_two (s : Fin 3 → Bool) :
    noContagionProb (fun _ _ => oneHalf) 2 s =
      (if s 0 then 1 else 1 - 1 / 2) * (if s 1 then 1 else 1 - 1 / 2) := by
  rw [noContagionProb, erase_two, Finset.prod_pair (by decide)]
  rfl

private theorem cascade_step (s : Fin 3 → Bool) (i : Fin 3) :
    bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf) s i =
      decide ((cascadeCost i : ℝ) ≤ 1 * 20 * noContagionProb (fun _ _ => oneHalf) i s) := by
  simp [bestResponse, certain]

private theorem cascade_round_one :
    bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
      (fun _ => false) = ![true, false, false] := by
  funext i
  rw [cascade_step]
  fin_cases i <;> simp [cascade_ncp_zero, cascade_ncp_one, cascade_ncp_two, cascadeCost] <;>
    norm_num

private theorem cascade_round_two :
    bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
      ![true, false, false] = ![true, true, false] := by
  funext i
  rw [cascade_step]
  fin_cases i <;> simp [cascade_ncp_zero, cascade_ncp_one, cascade_ncp_two, cascadeCost] <;>
    norm_num

private theorem cascade_round_three :
    bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
      ![true, true, false] = fun _ => true := by
  funext i
  rw [cascade_step]
  fin_cases i <;> simp [cascade_ncp_zero, cascade_ncp_one, cascade_ncp_two, cascadeCost] <;>
    norm_num

-- After two rounds agent 2 is still unprotected, so the bound of `card ι` rounds is attained.
example : (bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf))^[2]
    (fun _ => false) = ![true, true, false] := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply,
    cascade_round_one, cascade_round_two]

-- After three rounds everyone invests, and all-invest is the equilibrium the iteration reaches.
example : (bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf))^[3]
      (fun _ => false) = (fun _ => true) ∧
    (interdependentSecurityGame cascadeCost (fun _ => 20) (fun _ => certain)
      (fun _ _ => oneHalf)).IsNash (fun _ => true) := by
  have h3 : (bestResponse cascadeCost (fun _ => 20) (fun _ => certain)
      (fun _ _ => oneHalf))^[3] (fun _ => false) = fun _ => true := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_zero_apply, cascade_round_one, cascade_round_two, cascade_round_three]
  obtain ⟨-, -, ⟨σ, hσ, hiter⟩, -⟩ := equilibria_pigouvianTaxation_tipping cascadeCost
    (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
  have hσ' : σ = fun _ => true := (hiter 3 (by simp)).symm.trans h3
  exact ⟨h3, hσ' ▸ hσ⟩

/-! ### Tipping -/

-- Agents 0 and 1 form a tipping coalition: once they invest, agent 2 escapes contagion
-- surely and `18 ≤ 20`. All-invest is then an equilibrium, as `4 ≤ 20` and `8 ≤ 20`, and
-- with agents 0 and 1 held at investing one round of best responses reaches it.
example : (interdependentSecurityGame cascadeCost (fun _ => 20) (fun _ => certain)
      (fun _ _ => oneHalf)).IsNash (fun _ => true) ∧
    (fun (s : Fin 3 → Bool) (i : Fin 3) =>
      if i ∈ ({0, 1} : Finset (Fin 3)) then true
      else bestResponse cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf) s i)^[1]
      ![true, true, false] = fun _ => true := by
  obtain ⟨h1, -, -, -, -, -, -, h8⟩ := equilibria_pigouvianTaxation_tipping cascadeCost
    (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
  have hK : ∀ i ∉ ({0, 1} : Finset (Fin 3)),
      (interdependentSecurityGame cascadeCost (fun _ => 20) (fun _ => certain)
        (fun _ _ => oneHalf)).IsBestResponse i (fun j => decide (j ∈ ({0, 1} : Finset (Fin 3))))
        true := by
    intro i hi
    have hi2 : i = 2 := by
      revert i
      decide
    subst hi2
    rw [h1, cascade_ncp_two]
    norm_num [certain, cascadeCost]
  obtain ⟨hdyn, hnash⟩ := h8 {0, 1} hK
  refine ⟨hnash.mpr fun i hi => ?_, hdyn ![true, true, false] (by decide) 1 le_rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num [certain, cascadeCost]

/-! ### Tax on non-investment -/

-- A tax of 19, above every cost, leaves all-invest as the only equilibrium: none-invest is not
-- one, and the uniform distribution on the eight profiles is no coarse correlated equilibrium.
example : ¬ (taxedGame cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
      19).IsNash (fun _ => false) ∧
    ¬ NoRegretDynamics.IsCoarseCorrelatedEq
      (taxedGame cascadeCost (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf) 19).cost
      (fun _ => 1 / 8) 0 := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := equilibria_pigouvianTaxation_tipping cascadeCost
    (fun _ => 20) (fun _ => certain) (fun _ _ => oneHalf)
  have hτ : ∀ i, (cascadeCost i : ℝ) < 19 := by
    intro i
    fin_cases i <;> simp [cascadeCost] <;> norm_num
  obtain ⟨-, hnash, hcce⟩ := h7 19 hτ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun ((hnash _).mp h) 0
    simp at this
  · have := congrFun ((hcce _).mp h) (fun _ => true)
    norm_num at this

/-! ### Zero transmission

The large-population clause needs a positive transmission probability: with `q₀ = 0` no
contagion ever happens, and investing at cost 95 below `p L = 100` is weakly dominant in every
symmetric game, whatever the number of agents. -/

example (n : ℕ) (i : Fin n) :
    (interdependentSecurityGame (fun _ : Fin n => 95) (fun _ => 1000) (fun _ => oneTenth)
      (fun _ _ => never)).IsWeaklyDominant i true := by
  obtain ⟨h1, -⟩ := equilibria_pigouvianTaxation_tipping (fun _ : Fin n => 95)
    (fun _ => 1000) (fun _ => oneTenth) (fun _ _ => never)
  intro s t
  have hbr := (h1 i s).mpr (by
    simp only [noContagionProb, never, sub_zero, ite_self, Finset.prod_const_one, mul_one]
    norm_num [oneTenth])
  exact hbr t


end

end MathlibExtTest.GameTheory.InterdependentSecurityEquilibria
