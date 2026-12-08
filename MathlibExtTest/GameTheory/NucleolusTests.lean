/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Nucleolus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.Nucleolus MathlibExt.GameTheory.ShapleyValue

-- Neither the empty coalition nor the grand coalition contributes to the profile.
example : properCoalitions (Player := Fin 1) = ∅ := by decide
example : properCoalitions (Player := Fin 2) = {{0}, {1}} := by decide

private def zeroOne : CoopGame (Fin 1) := ⟨fun _ => 0, rfl⟩

private theorem onePlayerProfile (x : Fin 1 → ℝ) : excessProfile zeroOne x = [] := by
  have h : (properCoalitions (Player := Fin 1)).card = 0 := by decide
  exact List.length_eq_zero_iff.mp ((length_excessProfile zeroOne x).trans h)

-- The single player must receive the grand worth even though the profile is empty.
example : (fun _ => 0) ∈ prenucleolus zeroOne := by
  refine ⟨?_, ?_⟩
  · simp [preimputations, zeroOne]
  · intro y _
    rw [onePlayerProfile, onePlayerProfile]

-- With one player there is no proper nonempty coalition, so every slack, negative ones
-- included, keeps the efficient payoff in the strong ε-core.
example (ε : ℝ) : (fun _ => 0) ∈ strongEpsilonCore zeroOne ε := by
  refine ⟨by simp [preimputations, zeroOne], ?_⟩
  simp [show properCoalitions (Player := Fin 1) = ∅ by decide]

example : (fun _ => 0) ∈ nucleolus zeroOne := by
  refine ⟨?_, ?_⟩
  · simp [imputations, preimputations, zeroOne]
  · intro y _
    rw [onePlayerProfile, onePlayerProfile]

example : (fun _ => 1) ∉ prenucleolus zeroOne := by
  intro h
  have hc := prenucleolus_subset_preimputations zeroOne h
  norm_num [preimputations, zeroOne, Fin.sum_univ_one] at hc

private noncomputable def incompatible : CoopGame (Fin 2) := by
  classical
  exact ⟨fun S => if S = ∅ ∨ S = Set.univ then 0 else 1, by simp⟩

-- An efficient payoff need not be individually rational.
example : (fun _ => 0) ∈ preimputations incompatible := by
  classical
  simp [preimputations, incompatible]

example : (fun _ => 0) ∉ imputations incompatible := by
  classical
  intro h
  have notEmpty : ({0} : Set (Fin 2)) ≠ ∅ := by simp
  have notGrand : ({0} : Set (Fin 2)) ≠ Set.univ := by
    intro hS
    have hm : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hS ▸ Set.mem_univ _
    simp at hm
  have hs := h.2 (0 : Fin 2)
  norm_num [incompatible, notEmpty, notGrand] at hs

-- Repeated excesses occupy separate entries; they are not collapsed into a set.
example : (excessProfile incompatible (fun _ => 0)).length = 2 := by
  rw [length_excessProfile]
  decide

-- If largest excesses tie, the second-largest one decides the lexicographic comparison.
example : ([3, 1] : List ℝ) < [3, 2] := List.Lex.cons (List.Lex.rel (by norm_num))

private noncomputable def paired : CoopGame (Fin 3) := by
  classical
  exact ⟨fun S => if 0 ∈ S ∧ 1 ∈ S then (if 2 ∈ S then 1 else 2) else 0, by simp⟩

private noncomputable def splitPair (i : Fin 3) : ℝ := if i = 2 then 0 else 1 / 2
private def payFirst (i : Fin 3) : ℝ := if i = 0 then 1 else 0

private theorem splitPair_imputation : splitPair ∈ imputations paired := by
  classical
  constructor
  · change (∑ i, splitPair i) = paired.charFun Set.univ
    norm_num [Fin.sum_univ_succ, splitPair, paired]
  · norm_num [Fin.forall_fin_succ, splitPair, paired]

private theorem payFirst_imputation : payFirst ∈ imputations paired := by
  classical
  constructor
  · change (∑ i, payFirst i) = paired.charFun Set.univ
    norm_num [Fin.sum_univ_succ, payFirst, paired]
  · norm_num [Fin.forall_fin_succ, payFirst, paired]

private theorem paired_profile_eq (x : Fin 3 → ℝ) (l : List ℝ)
    (hm : (l : Multiset ℝ) = properCoalitions.val.map (excess paired x))
    (hl : l.Pairwise (· ≥ ·)) : excessProfile paired x = l := by
  have hperm : (excessProfile paired x).Perm l := by
    apply Multiset.coe_eq_coe.mp
    rw [excessProfile_val, hm]
  exact hperm.eq_of_pairwise' (r := (· ≥ ·)) (excessProfile_pairwise paired x) hl

private theorem splitPair_profile :
    excessProfile paired splitPair = [1, 0, -1 / 2, -1 / 2, -1 / 2, -1 / 2] := by
  refine paired_profile_eq _ _ ?_ ?_
  · have hs : (properCoalitions (Player := Fin 3)).val =
        ↑([{0, 1}, {2}, {0}, {0, 2}, {1}, {1, 2}] : List (Finset (Fin 3))) := by decide
    rw [hs]
    norm_num [Multiset.map_coe, excess, paired, splitPair, Finset.sum_insert]
  · norm_num [List.pairwise_cons]

private theorem payFirst_profile : excessProfile paired payFirst = [1, 0, 0, 0, -1, -1] := by
  refine paired_profile_eq _ _ ?_ ?_
  · have hs : (properCoalitions (Player := Fin 3)).val =
        ↑([{0, 1}, {2}, {1}, {1, 2}, {0}, {0, 2}] : List (Finset (Fin 3))) := by decide
    rw [hs]
    norm_num [Multiset.map_coe, excess, paired, payFirst, Finset.sum_insert]
  · norm_num [List.pairwise_cons]

private theorem splitPair_lt_payFirst :
    excessProfile paired splitPair < excessProfile paired payFirst := by
  rw [splitPair_profile, payFirst_profile]
  exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by norm_num)))

-- Both payoffs are imputations and share their two largest excesses. The next excess,
-- not the maximum excess, rules out the unequal split for both solution concepts.
example : payFirst ∈ imputations paired ∧ payFirst ∉ nucleolus paired := by
  refine ⟨payFirst_imputation, fun h => ?_⟩
  exact (not_le_of_gt splitPair_lt_payFirst) (h.2 splitPair splitPair_imputation)

example : payFirst ∈ preimputations paired ∧ payFirst ∉ prenucleolus paired := by
  refine ⟨imputations_subset_preimputations paired payFirst_imputation, fun h => ?_⟩
  exact (not_le_of_gt splitPair_lt_payFirst)
    (h.2 splitPair (imputations_subset_preimputations paired splitPair_imputation))
