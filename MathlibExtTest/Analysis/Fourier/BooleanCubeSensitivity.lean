/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSensitivity

open BooleanCube

/-- Flipping coordinate zero changes it, but does not change coordinate one. -/
example : flipBlock (fun _ : Fin 2 => false) {0} 0 = true ∧
    flipBlock (fun _ : Fin 2 => false) {0} 1 = false := by
  simp

/-- Neither single-coordinate nor block sensitivity detects a constant function. -/
example (n : ℕ) (b : Bool) :
    sensitivity (fun _ : BoolCube n => b) = 0 ∧
      blockSensitivity (fun _ : BoolCube n => b) = 0 :=
  ⟨sensitivity_const b, blockSensitivity_const b⟩

/-- The zero input is sensitive in the only coordinate of a one-bit projection. -/
example : 0 < sensitivity (fun x : BoolCube 1 => x 0) := by
  let x : BoolCube 1 := fun _ => false
  apply lt_of_lt_of_le ?_ (sensitivityAt_le_sensitivity _ x)
  rw [sensitivityAt_eq_card_filter]
  apply Finset.card_pos.mpr
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x]⟩⟩

/-- At the zero input of two-bit AND there is no sensitive coordinate, but
flipping both coordinates together produces a sensitive block. -/
example : sensitivityAt (fun x : BoolCube 2 => x 0 && x 1) (fun _ => false) = 0 ∧
    1 ≤ blockSensitivity (fun x : BoolCube 2 => x 0 && x 1) := by
  let f : BoolCube 2 → Bool := fun x => x 0 && x 1
  let x : BoolCube 2 := fun _ => false
  let B : Finset (Fin 2) := Finset.univ
  change sensitivityAt f x = 0 ∧ 1 ≤ blockSensitivity f
  constructor
  · rw [sensitivityAt_eq_card_filter]
    have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have h0 : (Finset.univ.filter fun i => f (flipBlock x {i}) ≠ f x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hflip := (Finset.mem_filter.mp hi).2
      rcases hall i with rfl | rfl <;> simp [f, x] at hflip
    simp [h0]
  · have hdisjoint : ∀ A ∈ ({B} : Finset (Finset (Fin 2))),
        ∀ C ∈ ({B} : Finset (Finset (Fin 2))), A ≠ C → Disjoint A C := by
      intro A hA C hC hne
      exact (hne ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hC).symm)).elim
    have hsensitive : ∀ C ∈ ({B} : Finset (Finset (Fin 2))),
        C.Nonempty ∧ f (flipBlock x C) ≠ f x := by
      intro C hC
      rw [Finset.mem_singleton.mp hC]
      exact ⟨⟨0, Finset.mem_univ _⟩, by simp [B, f, x]⟩
    calc
      1 = ({B} : Finset (Finset (Fin 2))).card := by simp
      _ ≤ blockSensitivityAt f x := card_le_blockSensitivityAt f x _ hdisjoint hsensitive
      _ ≤ _ := blockSensitivityAt_le_blockSensitivity f x

open scoped BigOperators

/-- An independent upper bound: a disjoint family of nonempty subsets of two
coordinates has at most two members. Each block contributes at least one
coordinate, and the union cannot exceed the two-coordinate ground set. -/
private theorem card_le_two (S : Finset (Finset (Fin 2)))
    (hd : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hn : ∀ A ∈ S, A.Nonempty) : S.card ≤ 2 := by
  have hdisjoint : (S : Set (Finset (Fin 2))).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact hd A hA B hB hne
  calc
    S.card = ∑ A ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ A ∈ S, A.card := Finset.sum_le_sum fun A hA => Finset.card_pos.mpr (hn A hA)
    _ = (S.biUnion id).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ 2 := by simpa using (Finset.card_le_univ (S.biUnion id))

/-- Both singleton flips are sensitive at zero for two-bit OR. Together they
attain block sensitivity two. Counting the jointly sensitive two-bit block as
well would give an incorrect value of three. Both global measures are two. -/
example :
    let f : BoolCube 2 → Bool := fun x => x 0 || x 1
    sensitivity f = 2 ∧ blockSensitivityAt f (fun _ => false) = 2 ∧ blockSensitivity f = 2 := by
  let f : BoolCube 2 → Bool := fun x => x 0 || x 1
  let x : BoolCube 2 := fun _ => false
  let S : Finset (Finset (Fin 2)) := {{0}, {1}}
  have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hs : ∀ y : BoolCube 2, sensitivityAt f y ≤ 2 := by
    intro y
    rw [sensitivityAt_eq_card_filter]
    simpa using (Finset.card_le_univ (Finset.univ.filter fun i => f (flipBlock y {i}) ≠ f y))
  have hx : sensitivityAt f x = 2 := by
    rw [sensitivityAt_eq_card_filter]
    have heq : (Finset.univ.filter fun i => f (flipBlock x {i}) ≠ f x) = Finset.univ := by
      ext i
      rcases hall i with rfl | rfl <;> simp [f, x]
    simp [heq]
  have hb : ∀ y : BoolCube 2, blockSensitivityAt f y ≤ 2 := by
    intro y
    apply (blockSensitivityAt_le_iff f y 2).2
    intro C hd hC
    exact card_le_two C hd fun A hA => (hC A hA).1
  have he : blockSensitivityAt f x = 2 := by
    have hd : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := by decide
    have hm : ∀ A ∈ S, A.Nonempty ∧ f (flipBlock x A) ≠ f x := by
      intro A hA
      have hA' : A = {0} ∨ A = {1} := by simpa [S] using hA
      rcases hA' with rfl | rfl <;> simp [f, x]
    have hcard : S.card = 2 := by decide
    have hlo := card_le_blockSensitivityAt f x S hd hm
    rw [hcard] at hlo
    exact le_antisymm (hb x) hlo
  have hslo := sensitivityAt_le_sensitivity f x
  have hblo := blockSensitivityAt_le_blockSensitivity f x
  rw [hx] at hslo
  rw [he] at hblo
  change sensitivity f = 2 ∧ blockSensitivityAt f x = 2 ∧ blockSensitivity f = 2
  exact ⟨le_antisymm ((sensitivity_le_iff f 2).2 hs) hslo,
    he, le_antisymm ((blockSensitivity_le_iff f 2).2 hb) hblo⟩
