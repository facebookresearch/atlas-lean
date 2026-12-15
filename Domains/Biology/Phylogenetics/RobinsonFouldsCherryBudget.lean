/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsCherryMatches
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

/-!
# The common-cherry budget for unit-marker trees

A matched straight cherry is charged to its unique source left occurrence;
a matched crossed cherry is charged to its unique target left occurrence.
There are at most four such charges per covered element. The bound holds
for every label-preserving leaf bijection, even one that splits copies.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

-- The source cherry indices whose image appears as a cherry of the second tree.
noncomputable def matchingCherries {n m : ℕ} (e : LeafId n m ≃ LeafId n m) :
    Finset (Slot n m × Fin 2) := by
  classical
  exact Finset.univ.filter fun x => ∃ y : Slot n m × Fin 2,
    (cherry x.1 (slotPattern false x.1) x.2).map e.toEmbedding =
      cherry y.1 (slotPattern true y.1) y.2

-- The indices of matched cherries are exactly those with a target cherry of the same image.
theorem matchingCherries_mem {n m : ℕ} (e : LeafId n m ≃ LeafId n m)
    (x : Slot n m × Fin 2) : x ∈ matchingCherries e ↔ ∃ y : Slot n m × Fin 2,
      (cherry x.1 (slotPattern false x.1) x.2).map e.toEmbedding =
        cherry y.1 (slotPattern true y.1) y.2 := by
  classical
  simp [matchingCherries]

private theorem cherry_slot_eq {n m : ℕ} {s t : Slot n m} {b c : Bool} {i j : Fin 2}
    (h : cherry s b i = cherry t c j) : s = t := by
  have hn : (cherryPositions b i).Nonempty :=
    (by decide : ∀ b : Bool, ∀ i : Fin 2, (cherryPositions b i).Nonempty) b i
  obtain ⟨k, hk⟩ := hn
  have hs : position s k ∈ cherry s b i := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  rw [h] at hs
  obtain ⟨l, _, he⟩ := Finset.mem_image.mp hs
  have he' : t = s ∧ l = k := by
    simpa only [position, Sum.inr.injEq, Prod.mk.injEq] using he
  exact he'.1.symm

private theorem falsePattern_left {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (s : Slot n m)
    (h : slotPattern false s = false) : s = .inl (element triple s) := by
  cases s with
  | inl i => rfl
  | inr p => simp [slotPattern] at h

private theorem truePattern_left {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (s : Slot n m)
    (h : slotPattern true s = true) : s = .inl (element triple s) := by
  cases s with
  | inl i => rfl
  | inr p => simp [slotPattern] at h

private theorem fixes_uncovered_slot {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (htriple : ∀ j, Function.Injective (triple j)) (covered : Finset (Fin n))
    (preserved : ∀ j i, triple j i ∉ covered → (branch j).map e.toEmbedding = branch j)
    (s : Slot n m) (hfree : element triple s ∉ covered) (k : Fin 4) :
    e (position s k) = position s k := by
  cases s with
  | inl a =>
    exact preserved_occurrences_fix_left triple e tags a k htriple (fun j i he =>
      preserved j i (he.symm ▸ hfree))
  | inr x =>
    exact preserved_branch_fixes_leaves triple e tags x.1 (htriple x.1)
      (preserved x.1 x.2 hfree) x.2 k

/-- **Bound all matched cherries by covered elements.**
If each branch meeting an uncovered element is preserved, the number of matched cherries
is at most four times the number of covered elements. This bound is derived here.

Source: derived here. -/
theorem matchingCherries_card_le {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (htriple : ∀ j, Function.Injective (triple j)) (covered : Finset (Fin n))
    (preserved : ∀ j i, triple j i ∉ covered → (branch j).map e.toEmbedding = branch j) :
    (matchingCherries e).card ≤ 4 * covered.card := by
  classical
  let f (x : Slot n m × Fin 2) : Fin n × (Bool × Fin 2) :=
    (element triple x.1, slotPattern false x.1, x.2)
  have hin : Set.MapsTo f (matchingCherries e : Set _)
      ((covered ×ˢ (Finset.univ : Finset (Bool × Fin 2)) : Finset _) : Set _) := by
    intro x hx
    change f x ∈ covered ×ˢ Finset.univ
    apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    by_contra hfree
    obtain ⟨y, hy⟩ := (matchingCherries_mem e x).mp hx
    exact fixed_occurrence_noCherryMatch triple e x.1 y.1 false x.2 y.2
      (fixes_uncovered_slot triple e tags htriple covered preserved x.1 hfree) hy
  have hj : (matchingCherries e : Set _).InjOn f := by
    intro x hx x' hx' hkey
    have hE : element triple x.1 = element triple x'.1 := congrArg Prod.fst hkey
    have hB : slotPattern false x.1 = slotPattern false x'.1 :=
      congrArg (fun p : Fin n × (Bool × Fin 2) => p.2.1) hkey
    have hI : x.2 = x'.2 := congrArg (fun p : Fin n × (Bool × Fin 2) => p.2.2) hkey
    apply Prod.ext _ hI
    by_cases hfalse : slotPattern false x.1 = false
    · rw [falsePattern_left triple x.1 hfalse,
        falsePattern_left triple x'.1 (hB.symm.trans hfalse), hE]
    · have htrue : slotPattern false x.1 = true := Bool.eq_true_of_not_eq_false hfalse
      obtain ⟨y, hy⟩ := (matchingCherries_mem e x).mp hx
      obtain ⟨y', hy'⟩ := (matchingCherries_mem e x').mp hx'
      obtain ⟨hEy, hBy, hIy⟩ := cherry_match_indices triple e tags hy
      obtain ⟨hEy', hBy', hIy'⟩ := cherry_match_indices triple e tags hy'
      have hyt : slotPattern true y.1 = true := hBy.symm.trans htrue
      have hy't : slotPattern true y'.1 = true := hBy'.symm.trans (hB.symm.trans htrue)
      have hys : y.1 = y'.1 := by
        rw [truePattern_left triple y.1 hyt, truePattern_left triple y'.1 hy't,
          ← hEy, ← hEy', hE]
      have hyi : y.2 = y'.2 := hIy.symm.trans (hI.trans hIy')
      have hsides : cherry y.1 (slotPattern true y.1) y.2 =
          cherry y'.1 (slotPattern true y'.1) y'.2 := by rw [hys, hyi]
      apply cherry_slot_eq
      exact (Finset.map_injective e.toEmbedding) (hy.trans (hsides.trans hy'.symm))
  have hh := Finset.card_le_card_of_injOn f hin hj
  rw [Finset.card_product] at hh
  simpa [Nat.mul_comm] using hh

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
