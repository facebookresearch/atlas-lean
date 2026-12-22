/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Spans

/-!
# Consequences of attaining the minimum block count

The count is symmetric although the implementation cuts the target and reads the
source. Furthermore a common adjacent pair of block words could be glued in both
strings. Thus no such ordered pair can occur on both sides of an optimum, independent
of which equal target occurrences were chosen to witness the common multiset.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open List.WordTiling

private theorem gluable {α : Type*} {a b c d : List (List α)} {u v : List α}
    (pm : (a ++ u :: v :: b).Perm (c ++ u :: v :: d)) : (a++(u++v)::b).Perm (c++(u++v)::d) := by
  have mid := ((List.perm_append_comm_assoc a [u,v] b).symm.trans pm).trans
    (List.perm_append_comm_assoc c [u,v] d)
  have rest : (a++b).Perm (c++d) := mid.cons_inv.cons_inv
  exact (List.perm_middle.trans (rest.cons (u++v))).trans List.perm_middle.symm

-- This is necessary, not a claim that every locally unmergeable partition is optimal; no
-- distinctness of the block spellings is assumed.
/-- **The partition returned by `solve` has no shared ordered pair of consecutive block words.** If
`solve A B = some (k, w)`, then no pair of words `u`, `v` occurs consecutively both in the source
blocks `pieces w.target w.order` and in the target blocks `w.target`.

Source: derived here (simultaneous two-block gluing argument for the minimum-partition
objective). -/
theorem no_common_duo {A B k w} (ret : solve A B = some (k, w))
    {a b c d : List (List ℕ)} {u v : List ℕ} (left : pieces w.target w.order = a ++ u :: v :: b)
    (right : w.target = c ++ u :: v :: d) : False := by
  obtain ⟨⟨tiles,ids,spells⟩,size,lower⟩ := (solve_spec ..).2 k w ret
  have pm := (pieces_perm ids).symm; rw [left,right] at pm
  have glue := gluable pm
  have q : (c++(u++v)::d).flatten = B := by simpa [right,List.append_assoc] using tiles.1
  have p : (a++(u++v)::b).flatten = A := by simpa [left,List.append_assoc] using spells
  have le := lower _ _ p q glue
  have n := (pieces_perm ids).length_eq.trans size; rw [left] at n
  simp only [List.length_append,List.length_cons] at le n; omega

-- A witness for either orientation supplies a competitor with the two block lists swapped; the
-- chosen occurrence IDs need not be invariant under the swap.
/-- **Swapping the input strings preserves the attained optimum, including failure.** For all `A`
and `B`, the block count returned by `solve A B` equals that returned by `solve B A`, and one fails
exactly when the other does.

Source: derived here (symmetry of the common-partition objective and the proved two-sided
optimum). -/
theorem score_symmetric (A B : List ℕ) : (solve A B).map Prod.fst = (solve B A).map Prod.fst := by
  by_cases related : A.Perm B
  · obtain ⟨⟨k,w⟩,h⟩ := Option.isSome_iff_exists.mp ((solve_spec A B).1.mpr related)
    obtain ⟨⟨j,v⟩,g⟩ := Option.isSome_iff_exists.mp ((solve_spec B A).1.mpr related.symm)
    obtain ⟨⟨wb,wp,wa⟩,wk,lo⟩ := (solve_spec ..).2 _ _ h
    obtain ⟨⟨va,vp,vb⟩,vj,low⟩ := (solve_spec ..).2 _ _ g
    have l := lo _ _ va.1 vb (pieces_perm vp); have r := low _ _ wb.1 wa (pieces_perm wp)
    rw [h,g]; simp only [Option.map_some]; congr 1; omega
  · have no := (solve_spec A B).1.not.mpr related
    have none := (solve_spec B A).1.not.mpr (fun h => related h.symm)
    cases eq : solve A B <;> cases e : solve B A <;> simp_all

/-- **Number of internal adjacent-symbol links retained by a nonempty-block tiling.** If `Q` tiles
`s` into nonempty blocks, the sum of `b.length - 1` over the blocks `b` of `Q`, plus the number of
blocks, equals `s.length`.

Source: sum of `block.length - 1` over the nonempty pieces of a word. -/
theorem internal_links {s : List ℕ} {Q : List (List ℕ)} (tiles : Tiles s Q) :
    (Q.map (fun b => b.length-1)).sum + Q.length = s.length := by
  obtain ⟨rfl,ne⟩ := tiles; induction Q with
  | nil => rfl
  | cons b bs ih =>
    have pos := List.length_pos_iff.mpr (ne b (.head _))
    have rest := ih (fun p m => ne p (.tail _ m))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.length_append]
    omega

end Cslib.Algorithms.Lean.CommonPartition
