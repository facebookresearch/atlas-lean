/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for flow decompositions and the k-Flow Decomposition problem

The test network is a diamond `0 → 1 → 3`, `0 → 2 → 3` with source `0`, sink `3` and flow values
`2` on the upper arcs and `3` on the lower arcs: arc positions `0 : 0 → 1`, `1 : 1 → 3`,
`2 : 0 → 2` and `3 : 2 → 3`. Its flow decomposes into the upper path with weight `2` and the lower
path with weight `3`, and into no fewer paths.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.FlowDecomposition

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MetaMathlibExt.BitstringEncoding

/-- The diamond network's arcs `((u, v), c)`. -/
def diamond : List ((ℕ × ℕ) × ℕ) := [((0, 1), 2), ((1, 3), 2), ((0, 2), 3), ((2, 3), 3)]

/-- Tails of the diamond's four arcs. -/
def dTail : Fin 4 → ℕ := arcTail diamond

/-- Heads of the diamond's four arcs. -/
def dHead : Fin 4 → ℕ := arcHead diamond

/-- Flows on the diamond's four arcs. -/
def dFlow : Fin 4 → ℕ := arcFlow diamond

/-- The upper and lower paths of the diamond, as arc positions. -/
def diamondPaths : Fin 2 → List (Fin 4) := ![[0, 1], [2, 3]]

/-- The weights `2` and `3` of the upper and lower paths. -/
def diamondWeights : Fin 2 → ℕ := ![2, 3]

/-- Arc accessors read the encoded triples. -/
example : dTail 2 = 0 ∧ dHead 2 = 2 ∧ dFlow 2 = 3 := ⟨rfl, rfl, rfl⟩

/-- The diamond is a `0`–`3` DAG, ranked by the vertex labels. -/
theorem diamond_isSTDag : IsSTDag dTail dHead 0 3 :=
  ⟨⟨id, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- A two-arc cycle has no rank, so it is no `s`–`t` DAG. -/
example : ¬IsSTDag (arcTail [((0, 1), 1), ((1, 0), 1)]) (arcHead [((0, 1), 1), ((1, 0), 1)])
    0 1 := by
  rintro ⟨⟨r, hr⟩, -⟩
  have h0 := hr (0 : Fin 2)
  have h1 := hr (1 : Fin 2)
  change r 0 < r 1 at h0
  change r 1 < r 0 at h1
  omega

/-- Swapping the terminals breaks the DAG conditions: an arc enters the declared source `3`. -/
example : ¬IsSTDag dTail dHead 3 0 := by
  rintro ⟨-, h, -⟩
  exact h 1 rfl

private theorem chain_of_eq {a b : Fin 4} (h : dHead a = dTail b) :
    ∀ c ∈ [b].head?, dHead a = dTail c := by
  intro c hc
  rw [List.head?_cons, Option.mem_some_iff] at hc
  rw [← hc]
  exact h

/-- The upper and lower paths are walks from `0` to `3`. -/
theorem diamond_walk (i : Fin 2) : IsArcWalk dTail dHead 0 3 (diamondPaths i) := by
  fin_cases i
  · exact walk_cons (l := [1]) rfl (walk_singleton rfl rfl) (chain_of_eq rfl)
  · exact walk_cons (l := [3]) rfl (walk_singleton rfl rfl) (chain_of_eq rfl)

/-- The upper path with weight `2` and the lower path with weight `3` decompose the flow. -/
theorem diamond_isFlowDecomposition :
    IsFlowDecomposition dTail dHead 0 3 dFlow diamondPaths diamondWeights :=
  isFlowDecomposition_iff.mpr ⟨diamond_walk, by decide, by simp only [Fin.sum_univ_two]; decide⟩

/-- Weights `3` and `2` on the upper and lower paths do not cover the arc `0 → 1`. -/
example : ¬IsFlowDecomposition dTail dHead 0 3 dFlow diamondPaths ![3, 2] := by
  intro h
  have := (isFlowDecomposition_iff.mp h).2.2 0
  rw [Fin.sum_univ_two] at this
  revert this
  decide

/-- The diamond's top-cut after vertex `0` holds the two arcs leaving `0`. -/
theorem diamond_topCut : topCut dTail dHead id 1 = {0, 2} := by
  decide

/-- The flow on the diamond is positive on every arc. -/
theorem diamond_flow_pos : ∀ e, 0 < dFlow e := by decide

/-- The vertex labels increase along every arc of the diamond. -/
theorem diamond_rank : ∀ e, id (dTail e) < id (dHead e) := by decide

/-- The diamond's flow decomposes into at most two paths. -/
theorem diamond_hasFlowDecomposition_two : HasFlowDecomposition dTail dHead 0 3 dFlow 2 :=
  ⟨2, le_rfl, diamondPaths, diamondWeights, diamond_isFlowDecomposition⟩

/-- The diamond's flow decomposes into no single path: its first top-cut has two arcs. -/
theorem diamond_not_hasFlowDecomposition_one : ¬HasFlowDecomposition dTail dHead 0 3 dFlow 1 := by
  rintro ⟨j, hj, p, w, h⟩
  have hc := card_topCut_le (i := 1) h diamond_rank diamond_flow_pos (by decide) (by decide)
  rw [diamond_topCut] at hc
  have h2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- The prescribed upper and lower paths take the weights `2` and `3`. -/
example : HasWeightAssignment dTail dHead 0 3 dFlow diamondPaths :=
  ⟨diamondWeights, diamond_isFlowDecomposition⟩

/-- Paths that all avoid the arc `0 → 2` have no weight assignment. -/
theorem not_hasWeightAssignment_of_not_mem {k : ℕ} (p : Fin k → List (Fin 4))
    (hp : ∀ j, 2 ∉ p j) : ¬HasWeightAssignment dTail dHead 0 3 dFlow p := by
  rintro ⟨w, h⟩
  have h2 := (isFlowDecomposition_iff.mp h).2.2 2
  have hc : ∀ i, (p i).count 2 = 0 := fun i => List.count_eq_zero.mpr (hp i)
  simp only [hc, mul_zero, Finset.sum_const_zero] at h2
  exact absurd h2 (by decide)

/-- Prescribing the upper path twice leaves the lower arcs uncovered: no weights work. -/
example : ¬HasWeightAssignment dTail dHead 0 3 dFlow (![[0, 1], [0, 1]] : Fin 2 → List (Fin 4)) :=
  not_hasWeightAssignment_of_not_mem _ (by decide)

/-- With weights in `{2, 3}` the diamond decomposes into two paths. -/
example : HasDecompositionWithWeightsIn dTail dHead 0 3 dFlow {u | u ∈ [2, 3]} 2 :=
  ⟨diamondPaths, diamondWeights, diamond_isFlowDecomposition, by decide⟩

/-- With weights in `{1}` two paths carry total weight `2`, short of the flow `5` leaving `0`. -/
theorem diamond_not_weightsIn_one :
    ¬HasDecompositionWithWeightsIn dTail dHead 0 3 dFlow {u | u ∈ [1]} 2 := by
  rintro ⟨p, w, h, hw⟩
  have hsum := sum_topCut_flow_eq (i := 1) h diamond_rank (by decide) (by decide)
  rw [diamond_topCut] at hsum
  have h1 : ∀ i, w i = 1 := fun i => by simpa using hw i
  have hl : ∑ e ∈ ({0, 2} : Finset (Fin 4)), dFlow e = 5 := by decide
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  omega

/-- The weights `2` and `3` fit the upper and lower paths. -/
example : HasPathsForWeights dTail dHead 0 3 dFlow diamondWeights :=
  ⟨diamondPaths, diamond_isFlowDecomposition⟩

/-- The decomposition with the weights read from the list `[2, 3]`. -/
theorem diamond_isFlowDecomposition_list :
    IsFlowDecomposition dTail dHead 0 3 dFlow diamondPaths (fun j : Fin 2 => [2, 3].get j) :=
  isFlowDecomposition_iff.mpr ⟨diamond_walk, by decide, by simp only [Fin.sum_univ_two]; decide⟩

/-- A path of weight `4` would need flow at least `4` on its arcs, and the diamond has none. -/
theorem diamond_not_pathsFor_one_four :
    ¬HasPathsForWeights dTail dHead 0 3 dFlow (fun j : Fin 2 => [1, 4].get j) := by
  rintro ⟨p, h⟩
  obtain ⟨e, he⟩ : ∃ e, e ∈ p 1 := by
    match hp : p 1 with
    | [] =>
      have := (h.1 1).1 hp
      exact absurd this (by decide)
    | e :: _ => exact ⟨e, List.mem_cons_self⟩
  have hle := weight_le_flow h he
  have hf : ∀ e', dFlow e' ≤ 3 := by decide
  have h4 : 4 ≤ dFlow e := hle
  have := hf e
  omega

/-- The arcs leaving `0`, one for each path, form a routing out of `{0}`. -/
theorem diamond_isRouting : IsRouting dTail dHead id 1 (![0, 2] : Fin 2 → Fin 4) := by
  unfold IsRouting
  decide

/-- Routing both paths over the upper arc misses the lower arc of the cut. -/
example : ¬IsRouting dTail dHead id 1 (![0, 0] : Fin 2 → Fin 4) := by
  unfold IsRouting
  decide

/-- An arc outside the cut is no routing value. -/
example : ¬IsRouting dTail dHead id 1 (![1, 2] : Fin 2 → Fin 4) := by
  unfold IsRouting
  decide

/-- Visiting vertex `1` moves the upper path from arc `0 → 1` to arc `1 → 3` and keeps the lower
path on arc `0 → 2`: an extension at number `1`. -/
example : IsExtension dTail dHead id 1 (![0, 2] : Fin 2 → Fin 4) ![1, 2] := by
  unfold IsExtension
  decide

/-- Moving the lower path to arc `2 → 3` while visiting vertex `1` is no extension. -/
example : ¬IsExtension dTail dHead id 1 (![0, 2] : Fin 2 → Fin 4) ![1, 3] := by
  unfold IsExtension
  decide

/-- The arcs the two paths use on the first two top-cuts form an extension. -/
example : IsExtension dTail dHead id 1 (![0, 2] : Fin 2 → Fin 4) ![1, 2] :=
  isExtension_of_mem (s := 0) (t := 3) (p := diamondPaths) diamond_walk diamond_rank
    (by decide) (by decide) (by decide) (by decide)

/-- Some routing out of `{0}` sends each path along one of its arcs. -/
example : ∃ g : Fin 2 → Fin 4, IsRouting dTail dHead id 1 g ∧ ∀ j, g j ∈ diamondPaths j :=
  exists_isRouting diamond_isFlowDecomposition diamond_rank diamond_flow_pos (by decide)
    (by decide)

/-- The flow across the first top-cut is the total weight `5`. -/
example : ∑ e ∈ topCut dTail dHead id 1, dFlow e = ∑ j, diamondWeights j :=
  sum_topCut_flow_eq diamond_isFlowDecomposition diamond_rank (by decide) (by decide)

/-- The diamond's flow takes two values, at most `2 ^ 2`. -/
example : (Finset.univ.image dFlow).card ≤ 2 ^ 2 :=
  card_image_flow_le diamond_isFlowDecomposition diamond_rank

open Classical in
/-- There are at most `2 ^ 2` routings of two paths over any top-cut of the diamond. -/
example : (Finset.univ.filter fun g : Fin 2 → Fin 4 => IsRouting dTail dHead id 1 g).card ≤
    2 ^ 2 :=
  card_routings_le _ _ _ _ _

/-- The k-Flow Decomposition problem accepts the encoded diamond with `k = 2`. -/
example : kfdParam (bitEncode ((0, 3, diamond) : NetworkCode)) 2 = true := by
  simp only [kfdParam, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨diamond_isSTDag, diamond_hasFlowDecomposition_two⟩

/-- The k-Flow Decomposition problem rejects the encoded diamond with `k = 1`. -/
example : kfdParam (bitEncode ((0, 3, diamond) : NetworkCode)) 1 = false := by
  simp only [kfdParam, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => diamond_not_hasFlowDecomposition_one h.2

/-- The k-Flow Decomposition problem rejects the encoded diamond with swapped terminals. -/
example : kfdParam (bitEncode ((3, 0, diamond) : NetworkCode)) 2 = false := by
  simp only [kfdParam, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => h.1.2.1 (1 : Fin 4) rfl

/-- The k-Flow Weight Assignment problem accepts the diamond with its upper and lower paths. -/
example : kfwaDec (bitEncode (((0, 3, diamond) : NetworkCode), [[0, 1], [2, 3]])) = true := by
  simp only [kfwaDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨diamond_isSTDag, diamondPaths, by decide,
    diamondWeights, diamond_isFlowDecomposition⟩

/-- The k-Flow Weight Assignment problem rejects the diamond with the upper path alone. -/
example : kfwaDec (bitEncode (((0, 3, diamond) : NetworkCode), [[0, 1]])) = false := by
  simp only [kfwaDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, p, hp, hw⟩
  have hP : ∀ i : Fin 1, (2 : ℕ) ∉ ([[0, 1]] : List (List ℕ)).get i := by decide
  exact not_hasWeightAssignment_of_not_mem (k := 1) p
    (fun i hm => hP i (by simpa [hp i] using List.mem_map_of_mem (f := Fin.val) hm)) hw

/-- The U-k-Flow Decomposition problem accepts the diamond with `U = {2, 3}` and `k = 2`. -/
example : weightSetKfdParam (bitEncode (((0, 3, diamond) : NetworkCode), [2, 3])) 2 = true := by
  simp only [weightSetKfdParam, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨diamond_isSTDag, diamondPaths, diamondWeights,
    diamond_isFlowDecomposition, by decide⟩

/-- The U-k-Flow Decomposition problem rejects the diamond with `U = {1}` and `k = 2`. -/
example : weightSetKfdParam (bitEncode (((0, 3, diamond) : NetworkCode), [1])) 2 = false := by
  simp only [weightSetKfdParam, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => diamond_not_weightsIn_one h.2

/-- The U-k-Flow Routing problem accepts the diamond with `U = {2, 3}` and weights `(2, 3)`. -/
example : weightSetKfrParam (bitEncode (((0, 3, diamond) : NetworkCode), [2, 3], [2, 3])) 2 =
    true := by
  simp only [weightSetKfrParam, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨diamond_isSTDag, rfl, by decide, diamondPaths, diamond_isFlowDecomposition_list⟩

/-- The U-k-Flow Routing problem rejects the diamond with weights `(1, 4)`. -/
example : weightSetKfrParam (bitEncode (((0, 3, diamond) : NetworkCode), [1, 4], [1, 4])) 2 =
    false := by
  simp only [weightSetKfrParam, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => diamond_not_pathsFor_one_four h.2.2.2

/-- The U-k-Flow Routing problem rejects a parameter that differs from the number of weights. -/
example : weightSetKfrParam (bitEncode (((0, 3, diamond) : NetworkCode), [2, 3], [2, 3])) 3 =
    false := by
  simp only [weightSetKfrParam, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.2.1 (by decide)

end DomainsTest.Biology.ComputationalBiology.FlowDecomposition
