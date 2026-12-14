/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Peel
public import Mathlib.Data.List.Sublists
import Mathlib.Data.List.MinMax

/-!
# One bin-packing witness per subset

For each possible last occurrence read the predecessor with that ID erased, extend it,
and retain a minimum-rank witness. A full layer is materialized before the next reads
it. No partitions of the input or permutations of the items are enumerated by the solver.
The one-open-bin extension is used over *all choices of the last item*, not in a fixed
online arrival order.
-/

public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Finset
variable {n : ℕ}

/-- **A witness minimizing the pair of occupied-bin count and open-bin load among all
indexed packings of a subset.** A small open load is used only to break bin-count ties.

Source: subset state invariant developed here. -/
@[expose] def Best (w : Fin n → ℕ) (C) (S : Finset (Fin n)) (bs) :=
  Packs w C S bs ∧ ∀ ds, Packs w C S ds → rank w C bs ≤ rank w C ds

/-- **Last-occurrence update.** The value retained by this minimization is the actual
list of bins, not just a pair of numbers.

Source: exact subset recurrence proved here. -/
def update (w : Fin n → ℕ) (C : ℕ) (prior : Finset (Fin n) → Bins (Fin n)) (S : Finset (Fin n)) :=
  ((S.sort.map (fun i => put w C i (prior (S.erase i)))).minOn? (rank w C)).getD []

/-- **On a nonempty subset of individually fitting items, optimal predecessors give an optimal
update.** Delete an occurrence from a competing packing's open bin and use dominance after
reinsertion. The raw update does not reject oversized items: even a singleton needs the fit
hypothesis for the returned bin to satisfy capacity.

Source: original-ID deletion and rank monotonicity proved here. -/
theorem update_best {w : Fin n → ℕ} {C S prior} (ne : S.Nonempty)
    (fit : ∀ i ∈ S, w i ≤ C) (ih : ∀ i ∈ S, Best w C (S.erase i) (prior (S.erase i))) :
    Best w C S (update w C prior S) := by
  let ls := S.sort.map (fun i => put w C i (prior (S.erase i)))
  have member {i} (m : i ∈ S) : put w C i (prior (S.erase i)) ∈ ls :=
    List.mem_map_of_mem ((S.mem_sort (· ≤ ·)).mpr m)
  obtain ⟨j,mj⟩ := ne; have nonempty := List.ne_nil_of_mem (member mj)
  let win := ls.minOn (rank w C) nonempty
  have eq : update w C prior S = win := by unfold update; change (ls.minOn? _).getD [] = _
                                           rw [List.minOn?_eq_some_minOn nonempty]; rfl
  rw [eq]; constructor
  · have m : win ∈ ls := List.minOn_mem; obtain ⟨i,mi,chosen⟩ := List.mem_map.mp m; rw [← chosen]
    have h := (S.mem_sort (· ≤ ·)).mp mi
    have new := packs_put (ih i h).1 (notMem_erase i S) (fit i h)
    simpa [insert_erase h] using new
  · intro ds d; obtain ⟨i,h,t,sub,le⟩ := peel d ⟨j,mj⟩
    have b := ih i h; have add := put_mono b.1 sub (fit i h) (b.2 t sub)
    exact (List.apply_minOn_le_of_mem (f := rank w C) (member h)).trans (add.trans le)

/-- **Materialized subset keys of one cardinality.** Each is generated from the
increasing list of the original universe's indices, without repeated occurrences.

Source: Mathlib `List.sublistsLen` on sorted finite sets. -/
@[expose] def keys (U : Finset (Fin n)) (k : ℕ) := (U.sort.sublistsLen k).map List.toFinset

/-- **Exactly a binomial number of subset rows are produced.** This bounds records,
not the bit complexity of list lookup, witness copying or summation.

Source: Mathlib `List.length_sublistsLen` specialized to occurrence sets. -/
theorem keys_length (U : Finset (Fin n)) (k) : (keys U k).length = U.card.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key {S U : Finset (Fin n)} (sub : S ⊆ U) : S ∈ keys U S.card := by
  let l := U.sort.filter (fun i => i ∈ S)
  have same : l.toFinset = S := by
    ext i; simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have nd : l.Nodup := (U.sort_nodup (· ≤ ·)).filter _
  have len : l.length = S.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

/-- **Compute a cardinality layer from the preceding layer.** With zero items the
packing is empty, not a single unused bin. A missing lookup has an empty fallback;
`layer_best` shows that every actual predecessor needed by the algorithm is present.

Source: witness-carrying tabulation of the subset recurrence here. -/
def layer (w : Fin n → ℕ) (C : ℕ) (U : Finset (Fin n)) : ℕ → List (Finset (Fin n) × Bins (Fin n))
  | 0 => [(∅,[])]
  | k+1 => let prev := layer w C U k
           (keys U (k+1)).map (fun S => (S,update w C (fun T => (prev.lookup T).getD []) S))

private theorem read_row (ks : List (Finset (Fin n))) (f : Finset (Fin n) → Bins (Fin n))
    {S} (m : S ∈ ks) : ((ks.map (fun T => (T,f T))).lookup S).getD [] = f S := by
  induction ks with
  | nil => cases m
  | cons a l ih =>
    by_cases e : a = S
    · subst a; simp
    · have neq := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [List.lookup_cons,neq] using ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

/-- **An optimal occupied-bin witness is stored for each subset of the requested size.**
All item sizes in that subset must fit, including the possible size zero. The caller
can evaluate just the layers through the desired subset cardinality.

Source: induction over actual subset-table lookups, proved here. -/
theorem layer_best (w : Fin n → ℕ) (C : ℕ) (U : Finset (Fin n)) (k) (S : Finset (Fin n))
    (sub : S ⊆ U) (sz : S.card = k) (fit : ∀ i ∈ S, w i ≤ C) :
    Best w C S (((layer w C U k).lookup S).getD []) := by
  induction k generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp sz
    simp only [layer,List.lookup_cons,beq_self_eq_true,Option.getD_some]
    exact ⟨⟨.nil,rfl,by simp⟩,fun _ _ => by simp [rank,active,OpenBinScore.key]⟩
  | succ k ih =>
    have m := has_key sub; rw [sz] at m
    rw [layer,read_row _ _ m]; apply update_best (card_pos.mp (by omega)) fit
    intro i mi; apply ih _ ((erase_subset ..).trans sub) (by rw [card_erase_of_mem mi]; omega)
    exact fun j mj => fit j (mem_of_mem_erase mj)

end Cslib.Algorithms.Lean.OfflinePacking
