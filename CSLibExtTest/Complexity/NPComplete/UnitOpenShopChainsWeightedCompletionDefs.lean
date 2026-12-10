/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopChainsWeightedCompletion (weight)
open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    unitOpenShopChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopChainsWeightedCompletionFeasible i := by
  simp [unitOpenShopChainsWeightedCompletionDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt {n : ℕ} (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (j : Fin n) :
    ¬ Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) j j := by
  have key : ∀ a b : Fin n,
      Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hj => lt_irrefl _ (key j j hj)

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)

/-- Two jobs of weight `1`, arcs `arcs`, weighted-completion bound `K`. -/
private abbrev two (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([1, 1], arcs, K)

private theorem chain_wellFormed (K : ℕ) : WellFormed (two [(0, 1)] K) :=
  ⟨by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- Job `0` runs in slots `0, 1` and job `1` in slots `2, 3`: completions `2` and `4`. -/
private theorem chain_six : UnitOpenShopChainsWeightedCompletionFeasible (two [(0, 1)] 6) := by
  refine ⟨fun k j => 2 * j.1 + k.1, ?_, by unfold weight; decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- Job `0`'s operations take two slots and job `1` follows both, so the completions are at
least `2` and `4`. -/
private theorem chain_five : ¬ UnitOpenShopChainsWeightedCompletionFeasible (two [(0, 1)] 5) := by
  rintro ⟨σ, ⟨-, hjob, hp⟩, hK⟩
  have n0 : σ 0 ⟨0, by decide⟩ ≠ σ 1 ⟨0, by decide⟩ :=
    fun e => absurd (hjob ⟨0, by decide⟩ e) (by decide)
  have n1 : σ 0 ⟨1, by decide⟩ ≠ σ 1 ⟨1, by decide⟩ :=
    fun e => absurd (hjob ⟨1, by decide⟩ e) (by decide)
  have p := fun k k' => hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) k k'
  have p00 := p 0 0
  have p01 := p 0 1
  have p10 := p 1 0
  have p11 := p 1 1
  change ∑ j : Fin 2, weight (two [(0, 1)] 5) j * (max (σ 0 j) (σ 1 j) + 1) ≤ 5 at hK
  rw [Fin.sum_univ_two] at hK
  change 1 * (max (σ 0 ⟨0, by decide⟩) (σ 1 ⟨0, by decide⟩) + 1) +
    1 * (max (σ 0 ⟨1, by decide⟩) (σ 1 ⟨1, by decide⟩) + 1) ≤ 5 at hK
  omega

/-- Without the arc the jobs overlap in opposite machine orders: completions `2` and `2`. -/
example : UnitOpenShopChainsWeightedCompletionFeasible (two [] 4) := by
  refine ⟨fun k j => if k.1 = j.1 then 0 else 1, ?_, by unfold weight; decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- The decision problem accepts the encoding of the chain with bound `6`. -/
example : unitOpenShopChainsWeightedCompletionDec (bitEncode (two [(0, 1)] 6)) = true := by
  simp [unitOpenShopChainsWeightedCompletionDec, bitDecode_bitEncode, chain_wellFormed,
    chain_six]

/-- It rejects the encoding of the well-formed chain with bound `5`. -/
example : WellFormed (two [(0, 1)] 5) ∧
    unitOpenShopChainsWeightedCompletionDec (bitEncode (two [(0, 1)] 5)) = false :=
  ⟨chain_wellFormed 5, by
    simp [unitOpenShopChainsWeightedCompletionDec, bitDecode_bitEncode, chain_five]⟩

/-- Malformed: the arc `(0, 5)` names a missing job, so it constrains nothing. -/
example : UnitOpenShopChainsWeightedCompletionFeasible ([1], [(0, 5)], 2) ∧
    ¬ WellFormed (([1], [(0, 5)], 2) : TwoProcessorUnitFlowShopChainsTardinessInstance) := by
  refine ⟨⟨fun k _ => k.1, ?_, by unfold weight; decide⟩,
    fun h => absurd (h.1 (0, 5) (by simp)).2 (by decide)⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) [true] = none := rfl
  simp [unitOpenShopChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
