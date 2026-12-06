/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tree.XBWT
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for runs of words and the XBWT of edge-labelled forests

Concrete checks of `runCount` and of each run lemma, a four-vertex forest `F` whose root has
children along edges labelled `5` and `7`, and in which the edges into `1` and into `3` share the
label `5`, its upward and outgoing labels, an XBWT of it, and a path `P`
whose XBWT is not the depth-order listing: `[1, 1, 0]` is an XBWT of `P`, while `[1, 0, 1]`
(depth order) and `[1, 0]` (a missing label) are not.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Tree.XBWT

open MathlibExt.Combinatorics.Tree.XBWT

/-! ## Runs -/

example : runCount ([] : List ℕ) = 0 := by decide
example : runCount [1, 1, 2, 2, 2, 1] = 3 := by decide
example : runCount [7, 7, 7] = 1 := by decide
example : runCount [1, 2, 1] ≠ 2 := by decide
example : runCount [1, 1, 2, 2, 2, 1] ≠ runCount [1, 2] := by decide

-- Inserting `1` into `[0, 0, 0, 0]` between two zeros adds exactly two runs.
example : runCount ([0, 0] ++ 1 :: [0, 0]) = runCount ([0, 0] ++ [0, 0]) + 2 := by decide
example : runCount ([0, 0] ++ 0 :: [1]) ≤ runCount ([0, 0] ++ [1]) + 2 :=
  runCount_append_cons_le _ _ _

-- Deleting the two letters `1, 2` from `[0, 1, 0, 2, 0]` removes four runs.
example : runCount [0, 1, 0, 2, 0] = runCount [0, 0, 0] + 2 * (5 - 3) := by decide
example : runCount [0, 1, 0, 2, 0] ≤ runCount [0, 0, 0] + 2 * (5 - 3) :=
  runCount_le_of_sublist (by decide)

-- Blocks `2, 0, 1, 3` of the letters `5, 6, 5, 5`: the empty block of `6` merges the fives.
example : runCount ([0, 1, 2, 3].flatMap fun x => List.replicate ([2, 0, 1, 3].getD x 0)
    ([5, 6, 5, 5].getD x 0)) = 1 := by decide
example : runCount ((([0, 1, 2, 3].filter fun x => [2, 0, 1, 3].getD x 0 ≠ 0).map
    fun x => [5, 6, 5, 5].getD x 0)) = 1 := by decide
example : runCount ([0, 1, 2, 3].map fun x => [5, 6, 5, 5].getD x 0) = 3 := by decide

example : runCount ([1, 1, 2].map Nat.succ) = runCount [1, 1, 2] :=
  runCount_map_of_injective Nat.succ_injective _
-- A non-injective map can merge runs.
example : runCount ([1, 2].map fun _ => 0) ≠ runCount [1, 2] := by decide

-- A nondecreasing list with repetitions and the strictly increasing list of its elements.
example : runCount ([1, 1, 2, 3, 3].map fun x => x % 2) = runCount ([1, 2, 3].map fun x => x % 2) :=
  runCount_map_eq_of_pairwise (by decide) (by decide)
    (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) _
example : runCount ([1, 1, 2, 3, 3].map fun x => x % 2) = 3 := by decide

/-! ## A four-vertex forest

The root `0` has children `1` and `2` along edges labelled `5` and `7`, and `3` is a child of `1`
along an edge labelled `5`. -/

/-- The four-vertex test forest. -/
def F : LabelledForest (Fin 4) ℕ where
  parent v := match v with
    | 0 => none
    | 1 => some (0, 5)
    | 2 => some (0, 7)
    | 3 => some (1, 5)
  depth v := match v with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 2
  depth_parent v u a h := by
    fin_cases v <;> cases h <;> rfl

example : F.upLabelWithin 1 3 = [5] := by decide
example : F.upLabelWithin 5 3 = [5, 5] := by decide
example : F.upLabelWithin 0 3 = [] := by decide
example : F.upLabelWithin 1 3 ≠ F.upLabel 3 := by decide
example : F.upLabel 3 = [5, 5] := by decide
example : F.upLabel 2 = [7] := by decide
example : F.upLabel 0 = [] := by decide
example : F.upLabel 2 ≠ [5] := by decide
example : F.upLabel 3 = 5 :: F.upLabel 1 := F.upLabel_eq_cons rfl
example : F.upLabel 0 = [] := F.upLabel_eq_nil rfl

example : F.outLabels 0 = {5, 7} := by decide
example : F.outLabels 1 = {5} := by decide
example : F.outLabels 3 = 0 := by decide
example : F.outLabels 1 ≠ {7} := by decide
example : (F.outLabels 0).count 5 = 1 := by decide
example : (F.outLabels 0).count 5 =
    (Finset.univ.filter fun c => F.parent c = some (0, 5)).card := F.count_outLabels 0 5
example : Multiset.card (F.outLabels 0) = 2 := by decide
example : Multiset.card (F.outLabels 0) =
    (Finset.univ.filter fun c => (F.parent c).map Prod.fst = some 0).card := F.card_outLabels 0
example : 7 ∈ F.outLabels 0 := (F.mem_outLabels 0 7).mpr ⟨2, rfl⟩
example : 7 ∉ F.outLabels 1 := by decide

-- Vertices in the order `0, 1, 3, 2` of their upward labels `[] < [5] < [5, 5] < [7]`; the root
-- may list its outgoing labels in either order.
example : F.IsXBWT [5, 7, 5] :=
  ⟨[0, 1, 3, 2], ![[5, 7], [5], [], []], by decide, by decide, by decide, by decide, rfl⟩
example : F.IsXBWT [7, 5, 5] :=
  ⟨[0, 1, 3, 2], ![[7, 5], [5], [], []], by decide, by decide, by decide, by decide, rfl⟩
example : ([5, 7, 5] : Multiset ℕ) = ∑ v, F.outLabels v :=
  LabelledForest.IsXBWT.coe_eq_sum_outLabels F
    ⟨[0, 1, 3, 2], ![[5, 7], [5], [], []], by decide, by decide, by decide, by decide, rfl⟩
example : ¬ F.IsXBWT [5, 5] := by
  intro h
  have := h.coe_eq_sum_outLabels
  revert this
  decide

/-! ## A path whose XBWT is not the depth-order listing

The path `0 → 1 → 2 → 3` with edge labels `1, 0, 1` has upward labels `[]`, `[1]`, `[0, 1]`,
`[1, 0, 1]`, so the vertices sort as `0, 2, 1, 3`. -/

/-- The four-vertex test path. -/
def P : LabelledForest (Fin 4) ℕ where
  parent v := match v with
    | 0 => none
    | 1 => some (0, 1)
    | 2 => some (1, 0)
    | 3 => some (2, 1)
  depth v := v.val
  depth_parent v u a h := by
    fin_cases v <;> cases h <;> rfl

example : P.upLabel 3 = [1, 0, 1] := by decide
example : P.upLabel 2 = [0, 1] := by decide
example : P.upLabel 2 ≠ [1, 0] := by decide
example : P.upLabel 2 < P.upLabel 1 := by decide

example : P.IsXBWT [1, 1, 0] :=
  ⟨[0, 2, 1, 3], ![[1], [0], [1], []], by decide, by decide, by decide, by decide, rfl⟩

example : ¬ P.IsXBWT [1, 0, 1] := by
  rintro ⟨ord, out, hnd, hall, hsort, hout, hL⟩
  have hperm : ord.Perm [0, 2, 1, 3] :=
    (List.perm_ext_iff_of_nodup hnd (by decide)).2 fun v =>
      iff_of_true (hall v) (by fin_cases v <;> decide)
  have hord : ord = [0, 2, 1, 3] := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => ?_) hsort (by decide) hperm
    have he := le_antisymm h₁ h₂
    revert he
    fin_cases a <;> fin_cases b <;> decide
  have h0 : out 0 = [1] := Multiset.coe_eq_singleton.mp ((hout 0).trans (by decide))
  have h1 : out 1 = [0] := Multiset.coe_eq_singleton.mp ((hout 1).trans (by decide))
  have h2 : out 2 = [1] := Multiset.coe_eq_singleton.mp ((hout 2).trans (by decide))
  have h3 : out 3 = [] := by
    have := (hout 3).trans (by decide : P.outLabels 3 = 0)
    simpa using this
  rw [hord] at hL
  simp [h0, h1, h2, h3] at hL

-- A word that misses one of the edge labels is not an XBWT of the path.
example : ¬ P.IsXBWT [1, 0] := by
  intro h
  have := h.coe_eq_sum_outLabels
  revert this
  decide

end MathlibExtTest.Combinatorics.Tree.XBWT
