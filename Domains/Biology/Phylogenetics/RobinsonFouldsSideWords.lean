/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawChecker
public import Mathlib.Data.Finset.SymmDiff

/-!
# Count RF discrepancies by scans of projected bit words

The same leaf order is used in both trees. Every edge side is presented by a
word in that order, so duplicate sides can be discarded by comparing words.
Counting each unmatched word once yields exactly the original finite-set
symmetric difference, including when degree-two vertices repeat a split.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open scoped symmDiff

private theorem eq_on_list_of_map_eq {α β : Type} (f g : α → β) (xs : List α)
    (h : xs.map f = xs.map g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.cons.inj h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih ht x hx

/-- **Project a side to its word in the source leaf order.** This is an injective representation.

Source: derived here. -/
def sideWord (t : TreeCode) : Finset (Leaf t) ↪ List Bool where
  toFun s := (leafVertices t).map fun l => decide (l ∈ s)
  inj' := by
    intro s r h
    ext x
    have he := eq_on_list_of_map_eq (fun l => decide (l ∈ s)) (fun l => decide (l ∈ r))
      (leafVertices t) h x (leafVertices_mem t x)
    exact decide_eq_decide.mp he

/-- **Collect the projected words of all oriented edges.** The list may contain duplicates.

Source: derived here. -/
def projectedWords (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) : List (List Bool) :=
  let V := List.finRange s.1.length
  V.flatMap (fun u => V.filterMap (fun v =>
    if (graph s).Adj u v then
      some ((leafVertices t).map fun l => a.mask (u, v) (place l))
    else none))

private theorem projected_word_of_side (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) (u v : Fin s.1.length) :
    sideWord t (Finset.univ.filter fun l : Leaf t => a.mask (u, v) (place l) = true) =
      (leafVertices t).map (fun l => a.mask (u, v) (place l)) := by
  change (leafVertices t).map _ = (leafVertices t).map _
  congr 1
  funext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases a.mask (u, v) (place l) <;> rfl

/-- **Deduplicated projected words equal the original projected sides under `sideWord`.**

Source: derived here. -/
theorem projectedWords_toFinset (t : TreeCode) {s : TreeCode} (a : TreeAudit s)
    (place : Leaf t → Fin s.1.length) :
    (projectedWords t a place).toFinset = (a.leafSides place).map (sideWord t) := by
  classical
  ext w
  simp only [List.mem_toFinset, projectedWords, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and, Finset.mem_map, TreeAudit.leafSides, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, Prod.exists]
  constructor
  · rintro ⟨u, v, h⟩
    by_cases he : (graph s).Adj u v
    · rw [ite_eq_left he] at h
      exact ⟨_, ⟨u, v, he, rfl⟩, (projected_word_of_side t a place u v).trans (Option.some.inj h)⟩
    · rw [ite_eq_right he] at h
      cases h
  · rintro ⟨_, ⟨u, v, he, rfl⟩, rfl⟩
    exact ⟨u, v, by rw [ite_eq_left he, projected_word_of_side t a place u v]⟩

/-- **Count distinct words absent from the other list.** A word contributes at its last
occurrence, so the executable scan need not maintain a separate set of seen words.

Source: derived here. -/
def missingWords (other : List (List Bool)) : List (List Bool) → ℕ
  | [] => 0
  | w :: tail =>
      missingWords other tail + (if w ∈ tail ∨ w ∈ other then 0 else 1)

/-- **The one-sided list scan counts exactly the set difference.**

Source: derived here. -/
theorem missingWords_eq_sdiff_card (words other : List (List Bool)) :
    missingWords other words = (words.toFinset \ other.toFinset).card := by
  induction words with
  | nil => simp [missingWords]
  | cons w tail ih =>
    simp only [missingWords, List.toFinset_cons, ih]
    by_cases ho : w ∈ other
    · have hm := List.mem_toFinset.mpr ho
      rw [ite_eq_left (Or.inr ho), Finset.insert_sdiff_of_mem _ hm, Nat.add_zero]
    · have hn : w ∉ other.toFinset := fun h => ho (List.mem_toFinset.mp h)
      rw [Finset.insert_sdiff_of_notMem _ hn, Finset.card_insert_eq_ite]
      by_cases ht : w ∈ tail <;> simp [ht, ho]

/-- **Count the disagreements of the projected side words.**

Source: derived here. -/
def projectedDisagreement {t s : TreeCode} (a : TreeAudit t) (b : TreeAudit s)
    (rows : List ℕ) : ℕ :=
  let left := projectedWords t a (fun l => l.val)
  let right := projectedWords t b (targetVertex b rows)
  missingWords right left + missingWords left right

/-- **The original distance is half the projected word disagreement.**

Source: derived here. -/
theorem maskDistance_eq_disagreement {t s : TreeCode} (a : TreeAudit t) (b : TreeAudit s)
    (rows : List ℕ) : maskDistance a b rows = projectedDisagreement a b rows / 2 := by
  classical
  let L := a.leafSides (fun l : Leaf t => l.val)
  let R := b.leafSides (targetVertex b rows : Leaf t → _)
  unfold projectedDisagreement
  simp only [missingWords_eq_sdiff_card, projectedWords_toFinset, ← Finset.map_sdiff,
    Finset.card_map]
  change (L ∆ R).card / 2 = ((L \ R).card + (R \ L).card) / 2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1

/-- **Test a signed RF bound without division.** A negative sign with zero magnitude is zero,
not a negative threshold. Every other negative threshold rejects.

Source: derived here. -/
theorem half_le_signed_iff (count : ℕ) (i : Instance) :
    ((count / 2 : ℕ) : ℤ) ≤ threshold i ↔
      (i.2.2.1 = false ∨ i.2.2.2 = 0) ∧ count ≤ 2 * i.2.2.2 + 1 := by
  rcases i with ⟨t, s, sign, magnitude⟩
  cases sign
  · change ((count / 2 : ℕ) : ℤ) ≤ (magnitude : ℤ) ↔
      (false = false ∨ magnitude = 0) ∧ count ≤ 2 * magnitude + 1
    simp only [eq_self, true_or, true_and]
    omega
  · change ((count / 2 : ℕ) : ℤ) ≤ -(magnitude : ℤ) ↔
      (true = false ∨ magnitude = 0) ∧ count ≤ 2 * magnitude + 1
    constructor
    · intro h
      exact ⟨Or.inr (by omega), by omega⟩
    · rintro ⟨h | h, hcount⟩
      · cases h
      · omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
