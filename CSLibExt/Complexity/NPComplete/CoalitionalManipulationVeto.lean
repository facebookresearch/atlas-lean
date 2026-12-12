/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationVetoDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.MultipleKnapsackComplete
import CSLibExt.Computability.Complexity.Karp.VetoManipulationHardnessMap
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
public import CSLibExt.GameTheory.VetoPartition
import CSLibExt.GameTheory.VetoKnapsack
import Mathlib.Tactic.IntervalCases

/-!
# CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for veto with three candidates is NP-complete

The decision problem `coalitionalManipulationVetoDec` asks, for weighted nonmanipulator votes
`S` over the candidates `0, 1, 2`, manipulator weights `T` and a preferred candidate `p`, whether
the manipulators can vote so that `p` is the unique winner of the veto rule, the scoring rule
with vector `(1, 1, 0)`. This module proves the two halves of its NP-completeness and combines
them.

* `coalitionalManipulationVeto_mem_NP`: the problem is in `Cslib.Complexity.NP`. The
  polynomial-time map `vetoMKMap` sends each bit string to a MULTIPLE KNAPSACK instance: the
  manipulators become value-`1` items of their weights, two forced fillers turn the knapsack
  capacities into the two winning conditions, and malformed input goes to a fixed no-instance.
  MULTIPLE KNAPSACK is in NP (`multipleKnapsackDec_mem_NP`).
* `partitionDec_polyManyOneRed_coalitionalManipulationVeto`: PARTITION reduces to the problem.
  The polynomial-time map `vetoMap` sends numbers `a₁, …, aₙ` with sum `s` to the instance with
  manipulator weights `2a₁, …, 2aₙ`, preferred candidate `0`, and nonmanipulator votes of weights
  `s`, `1`, `1` ranking `0`, `1`, `2` last (`partitionToVeto`).
* `coalitionalManipulationVeto_npComplete`: both together, with `partition_npComplete`.

* `coalitionalManipulationVetoFeasible_iff_sublist`: on well-formed instances, `p` can be made the
  unique veto winner exactly when some sublist `s` of the manipulator weights satisfies
  `v_p < v_lo + Σ s` and `v_p < v_hi + (Σ ws - Σ s)`, where `v_c` is the weight of the
  nonmanipulator votes ranking `c` last and `lo`, `hi` are the other two candidates. On rankings
  the veto score of a candidate is the total weight minus the weight of the votes ranking it last
  (`score_add_vetoCount`), and the arithmetic criterion for those weights is
  `exists_ballots_iff_sublist`.

Source: V. Conitzer, T. Sandholm and J. Lang, "When are elections with few candidates hard to
manipulate?", Journal of the ACM 54(3) (2007), Article 14, doi:10.1145/1236457.1236461,
Definition 1, Theorem 6 and Corollary 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationVeto

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
open MetaMathlibExt.Complexity.NPComplete.MultipleKnapsack
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity.Karp.VetoManipulation Cslib.GameTheory.VetoPartition

/-- On a ranking, the veto rule gives `0` points to the last candidate and `1` to the others. -/
private theorem points_veto {v : List ℕ} (hv : IsRanking v) {c : ℕ} (hc : c < 3) :
    points vetoVector v c = if v.getLast? = some c then 0 else 1 := by
  unfold IsRanking at hv
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, v = [a, b, d] := by
    match v, hv.length_eq with
    | [a, b, d], _ => exact ⟨a, b, d, rfl⟩
  have ha : a < 3 := by
    have := hv.mem_iff.mp (by simp : a ∈ [a, b, d]); simp at this; omega
  have hb : b < 3 := by
    have := hv.mem_iff.mp (by simp : b ∈ [a, b, d]); simp at this; omega
  have hd : d < 3 := by
    have := hv.mem_iff.mp (by simp : d ∈ [a, b, d]); simp at this; omega
  revert hv
  interval_cases a <;> interval_cases b <;> interval_cases d <;> interval_cases c <;> decide

/-- On rankings, a candidate's veto score plus the weight vetoing it is the total weight. -/
private theorem score_add_vetoCount (votes : List (List ℕ × ℕ))
    (hv : ∀ b ∈ votes, IsRanking b.1) {c : ℕ} (hc : c < 3) :
    score vetoVector votes c + vetoCount votes c = (votes.map Prod.snd).sum := by
  induction votes with
  | nil => rfl
  | cons b bs ih =>
    have hb := points_veto (hv b (List.mem_cons_self ..)) hc
    have ih' := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hcons : score vetoVector (b :: bs) c =
        b.2 * points vetoVector b.1 c + score vetoVector bs c := rfl
    rw [hcons]
    simp only [List.map_cons, List.sum_cons, vetoCount_cons]
    rw [hb]
    split_ifs <;> simp only [mul_zero, mul_one] <;> omega

/-- On well-formed instances, veto manipulation is a statement about veto weights alone. -/
private theorem feasible_iff_ballots (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ)
    (hS : ∀ b ∈ S, IsRanking b.1) (hp : p < 3) :
    ManipulationFeasible vetoVector (S, ws, p) ↔
      ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
        ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c := by
  have key : ∀ T : List (List ℕ), (∀ v ∈ T, IsRanking v) → ∀ c < 3,
      (score vetoVector (S ++ T.zip ws) c < score vetoVector (S ++ T.zip ws) p ↔
        vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c) := by
    intro T hT c hc
    have hall : ∀ b ∈ S ++ T.zip ws, IsRanking b.1 := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hS b hb
      · exact hT _ (List.of_mem_zip hb).1
    have e1 := score_add_vetoCount _ hall hc
    have e2 := score_add_vetoCount _ hall hp
    omega
  constructor
  · rintro ⟨T, hl, hT, hw⟩
    exact ⟨T, hl, hT, fun c hc hcp => (key T hT c hc).mp (hw c hc hcp)⟩
  · rintro ⟨T, hl, hT, hw⟩
    exact ⟨T, hl, hT, fun c hc hcp => (key T hT c hc).mpr (hw c hc hcp)⟩

/-- **Veto manipulation as a sublist criterion.** On a well-formed instance `(S, ws, p)`, the
manipulators can make `p` the unique veto winner exactly when some sublist `s` of their weights
`ws` satisfies `v p < v lo + Σ s` and `v p < v hi + (Σ ws - Σ s)`. Here `v c` is the total weight
of the votes of `S` ranking `c` last, and `lo`, `hi` are the lower and the higher of the two
candidates other than `p`: the manipulators in `s` veto `lo`, and the others veto `hi`. -/
public theorem coalitionalManipulationVetoFeasible_iff_sublist (S : List (List ℕ × ℕ))
    (ws : List ℕ) (p : ℕ) (h : WellFormed (S, ws, p)) :
    CoalitionalManipulationVetoFeasible (S, ws, p) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ vetoCount S p < vetoCount S (lowOpponent p) + s.sum ∧
        vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum) :=
  (feasible_iff_ballots S ws p h.1 h.2).trans (exists_ballots_iff_sublist S ws h.2)

/-- The image of an undecodable PARTITION string is a no-instance: with no manipulators,
candidates `0` and `1` tie. -/
private theorem not_feasible_vetoNoInstance :
    ¬ (WellFormed (([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) :
        CoalitionalManipulationInstance) ∧
      CoalitionalManipulationVetoFeasible
        (([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) :
          CoalitionalManipulationInstance)) := by
  rintro ⟨-, T, hT, -, h⟩
  rw [List.length_eq_zero_iff.mp hT] at h
  exact absurd (h 1 (by decide) (by decide)) (by decide)

/-- **PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for veto with three
candidates.** The reduction is polynomial-time and preserves the decision on every bit string.

Source: Conitzer, Sandholm and Lang (2007), Corollary 1. -/
public theorem partitionDec_polyManyOneRed_coalitionalManipulationVeto :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      coalitionalManipulationVetoDec := by
  classical
  refine ⟨vetoMap, isPolyTime_vetoMap, fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    rw [vetoMap_of_bitDecode_none h]
    delta coalitionalManipulationVetoDec
    simp only [partitionDec, h, bitDecode_bitEncode]
    exact (decide_eq_false not_feasible_vetoNoInstance).symm
  | some as =>
    rw [vetoMap_of_bitDecode_some h]
    delta coalitionalManipulationVetoDec
    simp only [partitionDec, h, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hw : WellFormed (partitionToVeto as) := partitionToVeto_wellFormed as
    change PartitionFeasible as ↔ WellFormed (partitionToVeto as) ∧
      CoalitionalManipulationVetoFeasible (partitionToVeto as)
    rw [← partitionToVeto_sublist_iff, and_iff_right hw]
    refine Iff.trans ?_ (coalitionalManipulationVetoFeasible_iff_sublist (partitionToVeto as).1
      (partitionToVeto as).2.1 (partitionToVeto as).2.2 hw).symm
    have hp : (partitionToVeto as).2.2 = 0 := rfl
    have hT : (partitionToVeto as).2.1 = as.map (2 * ·) := rfl
    rw [hp, hT, lowOpponent_zero, highOpponent_zero, vetoCount_partitionToVeto_zero,
      vetoCount_partitionToVeto_one, vetoCount_partitionToVeto_two]

/-- **CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for veto with three candidates belongs to
NP.** It reduces in polynomial time to MULTIPLE KNAPSACK, which belongs to NP. -/
public theorem coalitionalManipulationVeto_mem_NP :
    coalitionalManipulationVetoDec ∈ Cslib.Complexity.NP := by
  classical
  refine MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed multipleKnapsackDec_mem_NP
    ⟨vetoMKMap, isPolyTime_vetoMKMap, fun x => ?_⟩
  by_cases hv : ∃ S T p, bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3
  · obtain ⟨S, ws, p, h, hS, hp⟩ := hv
    have hm := vetoMKMap_of_valid h hS hp
    delta coalitionalManipulationVetoDec
    simp only [multipleKnapsackDec, h, hm]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hk := (coalitionalManipulationVetoFeasible_iff_sublist S ws p ⟨hS, hp⟩).trans
      (vetoKnapsack_feasible_iff S ws p).symm
    exact ⟨fun ⟨_, hf⟩ => hk.mp hf, fun hf => ⟨⟨hS, hp⟩, hk.mpr hf⟩⟩
  · rw [vetoMKMap_of_not_valid hv]
    have hk : multipleKnapsackDec (bitEncode (([], [], 1) : MultipleKnapsackInstance)) =
        false := by
      simpa [multipleKnapsackDec, noInstance] using MultipleKnapsack.not_feasible_noInstance
    rw [hk]
    delta coalitionalManipulationVetoDec
    split
    · rename_i i hi
      obtain ⟨S, ws, p⟩ := i
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨hS, hp⟩, -⟩
      exact hv ⟨S, ws, p, hi, hS, hp⟩
    · rfl

/-- **CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for veto with three candidates is
NP-complete.**

Source: Conitzer, Sandholm and Lang (2007), Corollary 1. -/
public theorem coalitionalManipulationVeto_npComplete :
    Cslib.Complexity.NPComplete coalitionalManipulationVetoDec :=
  Cslib.Complexity.NPComplete.mk coalitionalManipulationVeto_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed partition_npComplete.2
      partitionDec_polyManyOneRed_coalitionalManipulationVeto)

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationVeto
