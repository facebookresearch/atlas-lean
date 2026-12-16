/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawChecker
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange

/-!
# Check the original leaf bijection by target occurrence counts

After checking the row count and the label of each source leaf's target,
each target leaf must occur exactly once among the source leaf rows. The
original rows of nonleaves remain irrelevant.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

-- A leaf contributes its original optional row. Nonleaves contribute nothing.
def leafTargetAt (t : TreeCode) (rows : List ℕ) (i : Fin t.1.length) : Option ℕ :=
  if (graph t).degree i = 1 then rows[i.val]? else none

/-- **Collect the original target indices of the source leaves, in source vertex order.**

Source: derived here. -/
def leafTargets (t : TreeCode) (rows : List ℕ) : List ℕ :=
  (List.finRange t.1.length).filterMap (leafTargetAt t rows)

private def matchingSourceVertices (t : TreeCode) (rows : List ℕ) (k : ℕ) : List (Fin t.1.length) :=
  (List.finRange t.1.length).filter (fun i => decide (leafTargetAt t rows i = some k))

private theorem leafTargets_count_aux (t : TreeCode) (rows : List ℕ) (k : ℕ)
    (xs : List (Fin t.1.length)) :
    (xs.filterMap (leafTargetAt t rows)).count k =
      (xs.filter fun i => decide (leafTargetAt t rows i = some k)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : leafTargetAt t rows x with
    | none => simp [hx, ih]
    | some v =>
      by_cases hv : v = k
      · simp [hx, hv, ih]
      · simp [hx, hv, ih]

private theorem leafTargets_count (t : TreeCode) (rows : List ℕ) (k : ℕ) :
    (leafTargets t rows).count k = (matchingSourceVertices t rows k).length :=
  leafTargets_count_aux t rows k _

private theorem mem_matchingSourceVertices (t : TreeCode) (rows : List ℕ) (k : ℕ)
    (i : Fin t.1.length) : i ∈ matchingSourceVertices t rows k ↔
      (graph t).degree i = 1 ∧ rows[i.val]? = some k := by
  simp only [matchingSourceVertices, List.mem_filter, List.mem_finRange, true_and, leafTargetAt]
  by_cases hi : (graph t).degree i = 1 <;> simp [hi]

private theorem matchingSourceVertices_nodup (t : TreeCode) (rows : List ℕ) (k : ℕ) :
    (matchingSourceVertices t rows k).Nodup :=
  (List.nodup_finRange _).filter _

/-- **The exact original leaf check is a local row check and one occurrence per target leaf.**
Neither extra rows nor altered values on nonleaf rows are used as leaf evidence.

Source: derived here. -/
theorem isLeafMatch_iff_leafTargets (t s : TreeCode) (rows : List ℕ) :
    IsLeafMatch t s rows ↔
      rows.length = t.1.length ∧
      (∀ l : Leaf t, ∃ k : Leaf s, LeafRow rows l k ∧ leafLabel t l = leafLabel s k) ∧
      ∀ k : Leaf s, (leafTargets t rows).count k.1.val = 1 := by
  classical
  constructor
  · rintro ⟨hlen, hLocal, hInj, hSurj⟩
    refine ⟨hlen, hLocal, fun k => ?_⟩
    obtain ⟨l, hl⟩ := hSurj k
    let L := matchingSourceVertices t rows k.1.val
    have hL : l.1 ∈ L := (mem_matchingSourceVertices t rows k.1.val l.1).mpr ⟨l.2, hl⟩
    have hOnly (i : Fin t.1.length) (hi : i ∈ L) : i = l.1 := by
      obtain ⟨ha, hb⟩ := (mem_matchingSourceVertices t rows k.1.val i).mp hi
      have he : (⟨i, ha⟩ : Leaf t) = l := hInj _ _ (hb.trans hl.symm)
      exact congrArg Subtype.val he
    have hSet : L.toFinset = {l.1} := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨hOnly i, fun h => h.symm ▸ hL⟩
    rw [leafTargets_count]
    change L.length = 1
    rw [← List.toFinset_card_of_nodup (matchingSourceVertices_nodup t rows k.1.val),
      hSet, Finset.card_singleton]
  · rintro ⟨hlen, hLocal, hOnce⟩
    have hSingle (k : Leaf s) : ∃ i, matchingSourceVertices t rows k.1.val = [i] := by
      have hk := hOnce k
      rw [leafTargets_count] at hk
      exact List.length_eq_one_iff.mp hk
    refine ⟨hlen, hLocal, ?_, ?_⟩
    · intro l l' hRows
      obtain ⟨k, hk, _⟩ := hLocal l
      obtain ⟨i, hi⟩ := hSingle k
      have hl : l.1 ∈ matchingSourceVertices t rows k.1.val :=
        (mem_matchingSourceVertices t rows k.1.val l.1).mpr ⟨l.2, hk⟩
      have hl' : l'.1 ∈ matchingSourceVertices t rows k.1.val :=
        (mem_matchingSourceVertices t rows k.1.val l'.1).mpr ⟨l'.2, hRows.symm.trans hk⟩
      rw [hi, List.mem_singleton] at hl hl'
      exact Subtype.ext (hl.trans hl'.symm)
    · intro k
      obtain ⟨i, hi⟩ := hSingle k
      have hm : i ∈ matchingSourceVertices t rows k.1.val := by rw [hi]; exact List.mem_cons_self
      obtain ⟨ha, hb⟩ := (mem_matchingSourceVertices t rows k.1.val i).mp hm
      exact ⟨⟨i, ha⟩, hb⟩

/-- **Canonical targets emitted for the first `i` original source vertices.**

Source: derived here. -/
def leafTargetPrefix (t : TreeCode) (rows : List ℕ) (i : ℕ) : List ℕ :=
  ((List.finRange t.1.length).take i).filterMap (leafTargetAt t rows)

/-- **After the final source vertex the prefix contains all and only the leaf targets.**

Source: derived here. -/
theorem leafTargetPrefix_all (t : TreeCode) (rows : List ℕ) :
    leafTargetPrefix t rows t.1.length = leafTargets t rows := by
  simp only [leafTargetPrefix, leafTargets,
    List.take_of_length_le (show (List.finRange t.1.length).length ≤ t.1.length by simp)]

/-- **One guarded step of the original prefix appends at most one leaf target.**

Source: derived here. -/
theorem leafTargetPrefix_succ (t : TreeCode) (rows : List ℕ) (i : Fin t.1.length) :
    (leafTargetPrefix t rows (i.val + 1)).reverse =
      (leafTargetAt t rows i).toList ++ (leafTargetPrefix t rows i.val).reverse := by
  have hi : i.val < (List.finRange t.1.length).length := by
    simpa only [List.length_finRange] using i.isLt
  have hg : (List.finRange t.1.length)[i.val] = i := by
    rw [List.getElem_finRange]
    apply Fin.ext
    rfl
  rw [leafTargetPrefix, List.take_succ_eq_append_getElem hi, List.filterMap_append,
    List.reverse_append, hg]
  cases h : leafTargetAt t rows i <;> simp only [List.filterMap_cons, h,
    List.filterMap_nil, List.reverse_nil, List.reverse_singleton, Option.toList_none,
    Option.toList_some, leafTargetPrefix]

/-- **The original local matching requirement at a given source vertex.** A nonleaf does
not require a row; a leaf must name a leaf of equal label in the target.

Source: derived here. -/
def LocalLeafTarget (t s : TreeCode) (rows : List ℕ) (u : Fin t.1.length) : Prop :=
  ∀ h : (graph t).degree u = 1,
    ∃ k : Leaf s, LeafRow rows ⟨u, h⟩ k ∧ t.1.get u = leafLabel s k

/-- **For an existing source leaf row, decode the original target bound and label check.**

Source: derived here. -/
theorem localLeafTarget_iff (t s : TreeCode) (rows : List ℕ) (u : Fin t.1.length) (j : ℕ)
    (hu : (graph t).degree u = 1) (hrow : rows[u.val]? = some j) :
    LocalLeafTarget t s rows u ↔
      ∃ h : j < s.1.length, (graph s).degree ⟨j, h⟩ = 1 ∧ t.1.get u = s.1.get ⟨j, h⟩ := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := h hu
    have hj : j = v.1.val := Option.some.inj (hrow.symm.trans hv)
    refine ⟨hj.symm ▸ v.1.isLt, ?_⟩
    have hv' : (⟨j, hj.symm ▸ v.1.isLt⟩ : Fin s.1.length) = v.1 := Fin.ext hj
    rw [hv']
    exact ⟨v.2, he⟩
  · rintro ⟨h, hv, he⟩ _
    exact ⟨⟨⟨j, h⟩, hv⟩, hrow, he⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
