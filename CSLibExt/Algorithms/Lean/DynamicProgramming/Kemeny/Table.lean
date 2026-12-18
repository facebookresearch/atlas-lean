/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Recurrence
public import Mathlib.Data.List.Sublists

/-!
# Materializing candidate-subset consensus rows

Groups of subsets are processed in increasing cardinality. Within a layer there is one
score and one attaining ranking per subset. Earlier layers are retained for optional
tie reconstruction; the ordinary optimizer does not enumerate candidate permutations.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset List.PairPenalty

/-- **Keys for one cardinality layer.** `keys U k` lists each `k`-element subset of `U`
once, as the sets of the length-`k` sublists of the sorted list of `U`.

Source: `List.sublistsLen` applied to the sorted set. -/
@[expose] def keys (U : Finset ℕ) (k : ℕ) := (U.sort.sublistsLen k).map List.toFinset

/-- **A layer has `U.card.choose k` records.** The list `keys U k` has length
`U.card.choose k`.

Source: Mathlib `List.length_sublistsLen`. -/
theorem keys_length (U : Finset ℕ) (k) : (keys U k).length = U.card.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key {S U : Finset ℕ} (sub : S ⊆ U) : S ∈ keys U S.card := by
  let l := U.sort.filter (fun i => i ∈ S)
  have same : l.toFinset = S := by
    ext i; simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have nd : l.Nodup := (U.sort_nodup (· ≤ ·)).filter _
  have len : l.length = S.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

/-- **Stored cardinality layers** of (subset, score and attaining ranking) records.

Source: representation of the dynamic table here. -/
abbrev Table := List (List (Finset ℕ × (ℕ × List ℕ)))

/-- **Read the stored optimum and ranking for a subset.** A missing slot has an empty
fallback. For a table built through layer `k`, `read_best` guarantees an optimum for subsets
of the universe with at most `k` candidates, not for a layer that has yet to be built.

Source: cardinality-indexed lookup for the table constructed here. -/
@[expose] def readRow (tab : Table) (S : Finset ℕ) : ℕ × List ℕ :=
  ((tab[S.card]?.getD []).lookup S).getD (0,[])

/-- **Build the tables through the requested cardinality.** `table p U k` is the list of
layers `0, …, k`. Layer `0` is `[(∅, (0, []))]`. Layer `j + 1` pairs each `S` in
`keys U (j + 1)` with `choose p (readRow (table p U j)) S`.

Source: increasing-cardinality implementation of the exact subset recurrence. -/
def table (p : ℕ → ℕ → ℕ) (U : Finset ℕ) : ℕ → Table
  | 0 => [[(∅,(0,[]))]]
  | k+1 => let prev := table p U k
           prev ++ [(keys U (k+1)).map (fun S => (S,choose p (readRow prev) S))]

private theorem length_table (p : ℕ → ℕ → ℕ) (U k) : (table p U k).length = k+1 := by
  induction k <;> simp [table, *]

private theorem read_key (ks : List (Finset ℕ)) (f : Finset ℕ → ℕ × List ℕ) {S} (m : S ∈ ks) :
    ((ks.map (fun T => (T,f T))).lookup S).getD (0,[]) = f S := by
  induction ks with
  | nil => cases m
  | cons T ts ih =>
    by_cases e : T = S
    · subst T; simp
    · have neq := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [List.lookup_cons,neq] using ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

/-- **All in-range subset rows attain their minimum total pair penalty.** Evaluating
the full universe therefore yields the global optimum while intermediate rows can be
reused to characterize every tied optimum.

Source: induction using actual lookup and `choose_best`. -/
theorem read_best (p : ℕ → ℕ → ℕ) (U : Finset ℕ) (k S) (sub : S ⊆ U) (sz : S.card ≤ k) :
    Best p S (readRow (table p U k) S) := by
  induction k generalizing S with
  | zero => obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
            exact ⟨⟨.nil,rfl⟩,rfl,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    by_cases eq : S.card = k+1
    · have m := has_key sub; rw [eq] at m
      rw [table,readRow,List.getElem?_append_right (by simp [length_table,eq]),length_table,eq]
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]; rw [read_key _ _ m]
      apply choose_best _ (card_pos.mp (by omega)); intro x hx
      apply ih _ ((erase_subset ..).trans sub); rw [card_erase_of_mem hx]; omega
    · rw [table,readRow,List.getElem?_append_left (by rw [length_table]; omega)]
      exact ih S sub (by omega)

end Cslib.Algorithms.Lean.Kemeny
