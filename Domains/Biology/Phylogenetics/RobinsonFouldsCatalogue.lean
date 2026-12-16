/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Domains.Biology.Phylogenetics.RobinsonFouldsCherryBudget
public import Domains.Biology.Phylogenetics.RobinsonFouldsTriples

/-!
# Nontrivial split catalogue of the unit-marker trees

The three classes of nontrivial sides are distinguished by sizes 13, 4, and 2.
This makes the common-side bound a bound on matching indices, even when the
leaf bijection does not map occurrences intact.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

private theorem pos_inj {n m : ℕ} (s : Slot n m) : Function.Injective (position s) := by
  intro a b e
  simpa only [position, Sum.inr.injEq, Prod.mk.injEq, true_and] using e

private theorem pos_eq {n m : ℕ} {a b : Slot n m} {i j : Fin 4}
    (h : position a i = position b j) : a = b ∧ i = j := by
  simpa only [position, Sum.inr.injEq, Prod.mk.injEq] using h

/-- **An occurrence side has four leaves.**
An occurrence side has four leaves.

Source: derived here. -/
theorem occurrence_card {n m : ℕ} (s : Slot n m) : (occurrence s).card = 4 := by
  unfold occurrence
  rw [Finset.card_image_of_injective _ (pos_inj s)]
  simp

/-- **A cherry side has two leaves.**
A cherry side always has two leaves.

Source: derived here. -/
theorem cherry_card {n m : ℕ} (s : Slot n m) (b : Bool) (i : Fin 2) : (cherry s b i).card = 2 := by
  unfold cherry
  rw [Finset.card_image_of_injective _ (pos_inj s)]
  exact (by decide : ∀ b : Bool, ∀ i : Fin 2, (cherryPositions b i).card = 2) b i

/-- **A branch contains only its own marker.**
The only branch side containing marker `j` is branch `j` itself.

Source: derived here. -/
theorem marker_mem_branch_iff {n m : ℕ} (i j : Fin m) :
    (marker i : LeafId n m) ∈ branch j ↔ i = j := by
  simp [branch, marker, position]

/-- **A triple branch side has thirteen leaves.**
A branch side has a unique marker and 12 occurrence leaves.

Source: derived here. -/
theorem branch_card {n m : ℕ} (j : Fin m) : (branch (n := n) j).card = 13 := by
  let f (p : Fin 3 × Fin 4) : LeafId n m := position (.inr (j, p.1)) p.2
  have hf : Function.Injective f := by
    intro a b h
    have hh := pos_eq h
    have hfst : a.1 = b.1 := by simpa only [Sum.inr.injEq, Prod.mk.injEq, true_and] using hh.1
    exact Prod.ext hfst hh.2
  have hnot : marker j ∉ (Finset.univ : Finset (Fin 3 × Fin 4)).image f := by
    simp [f, marker, position]
  change (insert (marker j) ((Finset.univ : Finset (Fin 3 × Fin 4)).image f)).card = 13
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hf]
  decide

-- Branch, occurrence, and cherry index types of the nontrivial catalogue.
abbrev SideIndex (n m : ℕ) := Fin m ⊕ (Slot n m ⊕ (Slot n m × Fin 2))

-- The leaves of a nontrivial oriented side.
def nontrivialSide {n m : ℕ} (reverse : Bool) : SideIndex n m → Finset (LeafId n m)
  | .inl j => branch j
  | .inr (.inl s) => occurrence s
  | .inr (.inr (s, i)) => cherry s (slotPattern reverse s) i

private theorem occurrences_injective {n m : ℕ} :
    Function.Injective (occurrence : Slot n m → Finset (LeafId n m)) := by
  intro s t h
  have hs : position s (0 : Fin 4) ∈ occurrence s :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  rw [h] at hs
  obtain ⟨i, _, hh⟩ := Finset.mem_image.mp hs
  exact (pos_eq hh).1.symm

private theorem cherries_injective {n m : ℕ} (b : Bool) :
    Function.Injective (fun p : Slot n m × Fin 2 => cherry p.1 (slotPattern b p.1) p.2) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  change cherry s (slotPattern b s) i = cherry t (slotPattern b t) j at h
  have hnonempty := (by decide : ∀ b : Bool, ∀ i : Fin 2, (cherryPositions b i).Nonempty)
  obtain ⟨k, hk⟩ := hnonempty (slotPattern b s) i
  have hmem : position s k ∈ cherry s (slotPattern b s) i := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  rw [h] at hmem
  obtain ⟨l, _, he⟩ := Finset.mem_image.mp hmem
  have hst := (pos_eq he).1
  subst t
  have hpair : cherryPositions (slotPattern b s) i = cherryPositions (slotPattern b s) j := by
    exact (Finset.map_injective (⟨position s, pos_inj s⟩ : Fin 4 ↪ LeafId n m)) (by
      simp only [Finset.map_eq_image]; exact h)
  have hh := (by decide : ∀ b : Bool, Function.Injective (cherryPositions b)) (slotPattern b s)
  rw [hh hpair]

/-- **Nontrivial oriented sides have unique indices.**
Each nontrivial oriented side has exactly one index.

Source: derived here. -/
theorem nontrivialSide_injective {n m : ℕ} (b : Bool) :
    Function.Injective (nontrivialSide (n := n) (m := m) b) := by
  rintro (i | s | x) (j | t | y) h
  · have hi : (marker i : LeafId n m) ∈ branch i := (marker_mem_branch_iff i i).mpr rfl
    change branch i = branch j at h
    rw [h] at hi
    rw [(marker_mem_branch_iff i j).mp hi]
  · have hc := congrArg Finset.card h
    simp only [nontrivialSide, branch_card, occurrence_card] at hc
    omega
  · have hc := congrArg Finset.card h
    cases y
    simp only [nontrivialSide, branch_card, cherry_card] at hc
    omega
  · have hc := congrArg Finset.card h
    simp only [nontrivialSide, branch_card, occurrence_card] at hc
    omega
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (occurrences_injective h)
  · have hc := congrArg Finset.card h
    cases y
    simp only [nontrivialSide, occurrence_card, cherry_card] at hc
    omega
  · have hc := congrArg Finset.card h
    cases x
    simp only [nontrivialSide, branch_card, cherry_card] at hc
    omega
  · have hc := congrArg Finset.card h
    cases x
    simp only [nontrivialSide, occurrence_card, cherry_card] at hc
    omega
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (cherries_injective b h)

/-- **Nontrivial sides oriented away from the anchor.**
The nontrivial sides, without duplication and oriented away from the anchor.

Source: introduced here. -/
noncomputable def nontrivialSides {n m : ℕ} (b : Bool) : Finset (Finset (LeafId n m)) := by
  classical
  exact Finset.univ.image (nontrivialSide b)

/-- **Count all nontrivial oriented sides.**
The catalogue contains three sides per occurrence and one per branch.

Source: derived here. -/
theorem nontrivialSides_card {n m : ℕ} (b : Bool) :
    (nontrivialSides (n := n) (m := m) b).card = m + 3 * (n + 3 * m) := by
  classical
  unfold nontrivialSides
  rw [Finset.card_image_of_injective _ (nontrivialSide_injective b)]
  simp only [SideIndex, Slot, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
