/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FiniteTransformationPowers

/-! Concrete tests distinguish repetition of the whole map from repetition of one trajectory. -/

namespace FiniteTransformationPowersTest

open Function Set

private abbrev Onset {α : Type*} (f : α → α) (p : ℕ) :=
  IsLeast {k | ∃ q > 0, f^[k] = f^[k + q]} p

-- A finite table only needs checks at its proposed onset and the preceding index.
private theorem certify {α : Type*} [Fintype α] (f : α → α) (p L : ℕ) (hL : 0 < L)
    (hrepeat : f^[p] = f^[p + L]) (before : p = 0 ∨ f^[p - 1] ≠ f^[p - 1 + L])
    (smaller : ∀ q : Fin L, 0 < q.val → f^[p] ≠ f^[p + q.val]) :
    Onset f p ∧ recurrentPeriod f = L ∧ ∀ r, range f^[p + r] = periodicPts f := by
  obtain ⟨s, _, first, pos, phases, offsets, _, _, _⟩ := exists_stable_powers f
  have hsp := first.2 (show ∃ q > 0, f^[p] = f^[p + q] from ⟨L, hL, hrepeat⟩)
  have hd := (offsets p hsp L).mp hrepeat
  have he : s = p := by
    rcases before with hz | hb
    · omega
    · by_contra ne
      exact hb ((offsets _ (by omega : s ≤ p - 1) L).mpr hd)
  subst s
  have hl := Nat.le_of_dvd hL hd
  refine ⟨first, ?_, fun r ↦ (phases r).2⟩
  by_contra ne
  exact smaller ⟨_, lt_of_le_of_ne hl ne⟩ pos ((offsets p le_rfl _).mpr dvd_rfl)

-- The zero-bit cube has exactly one state, hence even an unspecified update is the identity.
private theorem zeroBits (f : (Fin 0 → Bool) → (Fin 0 → Bool)) :
    Fintype.card (Fin 0 → Bool) = 1 ∧ Onset f 0 ∧ recurrentPeriod f = 1 := by
  obtain ⟨first, period, _⟩ := certify f 0 1 (by decide) (Subsingleton.elim _ _)
    (Or.inl rfl) (by intro q hq; have := q.isLt; omega)
  exact ⟨by simp, first, period⟩

private def reset : Bool → Bool := fun _ ↦ false

private theorem constantUpdate : Onset reset 1 ∧ recurrentPeriod reset = 1 ∧
    ∀ r, range reset^[1 + r] = {false} := by
  obtain ⟨onset, per, images⟩ := certify reset 1 1 (by decide) (by decide)
    (Or.inr (by decide)) (by decide)
  have img : range reset^[1] = {false} := by
    ext b; change (∃ y, reset^[1] y = b) ↔ b = false; revert b; decide
  exact ⟨onset, per, fun r ↦ (images r).trans ((images 0).symm.trans img)⟩

-- Period one is a statement about successive maps, not a singleton image.
private theorem manyFixed : Onset (id : (Fin 2 → Bool) → _) 0 ∧
    recurrentPeriod (id : (Fin 2 → Bool) → _) = 1 ∧
    range (id : (Fin 2 → Bool) → _) = univ ∧
    (id (fun _ : Fin 2 ↦ false)) ≠ (id (fun _ : Fin 2 ↦ true)) := by
  obtain ⟨h, hL, _⟩ := certify (id : (Fin 2 → Bool) → _) 0 1 (by decide) rfl
    (Or.inl rfl) (by decide)
  exact ⟨h, hL, range_id, by decide⟩

private theorem twoCycle : Onset Bool.not 0 ∧ recurrentPeriod Bool.not = 2 := by
  obtain ⟨h, hL, _⟩ := certify Bool.not 0 2 (by decide) (by decide) (Or.inl rfl) (by decide)
  exact ⟨h, hL⟩

private def tail : Fin 4 → Fin 4 := fun x ↦ ⟨x.val - 1, by have := x.isLt; omega⟩

private theorem longTail : Onset tail 3 ∧ recurrentPeriod tail = 1 ∧
    ∀ r, range tail^[3 + r] = {0} := by
  obtain ⟨h, hL, imgs⟩ := certify tail 3 1 (by decide) (by decide) (Or.inr (by decide))
    (by decide)
  have img : range tail^[3] = {0} := by
    ext x; change (∃ y, tail^[3] y = x) ↔ x = 0; revert x; decide
  exact ⟨h, hL, fun r ↦ (imgs r).trans ((imgs 0).symm.trans img)⟩

-- 3 → 2 → 1 ⇄ 0. A return at 0 is not a return of the zeroth power.
private def mixed (x : Fin 4) : Fin 4 := if x = 0 then 1 else tail x

private theorem mixedTailCycle : Onset mixed 2 ∧ recurrentPeriod mixed = 2 ∧
    (∀ r, range mixed^[2 + r] = {0, 1}) ∧
    (IsPeriodicPt mixed 2 0 ∧ mixed^[0] ≠ mixed^[2]) ∧
    Finset.univ.lcm (minimalPeriod mixed) = 0 := by
  obtain ⟨h, hL, imgs⟩ := certify mixed 2 2 (by decide) (by decide) (Or.inr (by decide))
    (by decide)
  have img : range mixed^[2] = {0, 1} := by
    ext x; change (∃ y, mixed^[2] y = x) ↔ x = 0 ∨ x = 1; revert x; decide
  have recurrent : periodicPts mixed = {0, 1} := (imgs 0).symm.trans img
  refine ⟨h, hL, fun r ↦ (imgs r).trans recurrent, ⟨by decide, by decide⟩, ?_⟩
  apply Finset.lcm_eq_zero_iff.mpr
  refine ⟨3, Finset.mem_univ _, minimalPeriod_eq_zero_of_notMem_periodicPts ?_⟩
  rw [recurrent]; decide

-- The three-bit transition table consists of the cycles (0 1 2) and (3 4 5 6 7).
private def step (x : Fin 8) : Fin 8 := if x = 2 then 0 else if x = 7 then 3 else x + 1

private def bits (x : Fin 8) (i : Fin 3) : Bool := x.val.testBit i.val

private def index (b : Fin 3 → Bool) : Fin 8 :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0)

private def cubeStep (b : Fin 3 → Bool) : Fin 3 → Bool := bits (step (index b))

private theorem bitEncoding : (∀ x, index (bits x) = x) ∧ (∀ b, bits (index b) = b) := by decide

private theorem threeAndFive : Onset cubeStep 0 ∧ recurrentPeriod cubeStep = 15 ∧
    (∀ r, range cubeStep^[r] = univ) ∧
    Fintype.card (Fin 3 → Bool) < recurrentPeriod cubeStep ∧
    (∀ b, minimalPeriod cubeStep b = if index b < 3 then 3 else 5) ∧
    ¬ ∃ b, (periodicOrbit cubeStep b).length = recurrentPeriod cubeStep := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have lengths (b : Fin 3 → Bool) :
      minimalPeriod cubeStep b = if index b < 3 then 3 else 5 := by
    have cycles : ∀ b, (index b < 3 → IsPeriodicPt cubeStep 3 b) ∧
        (¬ index b < 3 → IsPeriodicPt cubeStep 5 b) ∧ ¬ IsFixedPt cubeStep b := by decide
    obtain ⟨three, five, moving⟩ := cycles b
    split <;> rename_i hb
    · exact minimalPeriod_eq_prime (three hb) moving
    · exact minimalPeriod_eq_prime (five hb) moving
  have repeats : cubeStep^[0] = cubeStep^[0 + 15] := by
    funext b
    symm
    apply (isPeriodicPt_iff_minimalPeriod_dvd (f := cubeStep) (x := b)).mpr
    rw [lengths]; split <;> decide
  have smaller (q : Fin 15) (pos : 0 < q.val) (bad : cubeStep^[0] = cubeStep^[0 + q.val]) :
      False := by
    have divides (x : Fin 8) : (if x < 3 then 3 else 5) ∣ q.val := by
      have hx : IsPeriodicPt cubeStep q.val (bits x) := by
        simpa only [IsPeriodicPt, IsFixedPt, Nat.zero_add, iterate_zero_apply] using
          (congrFun bad (bits x)).symm
      simpa only [lengths, bitEncoding.1] using hx.minimalPeriod_dvd
    have d₃ : 3 ∣ q.val := divides 0
    have d₅ : 5 ∣ q.val := divides 3
    have := q.isLt
    omega
  obtain ⟨h, hL, imgs⟩ := certify cubeStep 0 15 (by decide) repeats (Or.inl rfl) smaller
  have recs : periodicPts cubeStep = univ := (imgs 0).symm.trans range_id
  refine ⟨h, hL, fun r ↦ by simpa using (imgs r).trans recs, by simp [hL], lengths, ?_⟩
  rintro ⟨b, hb⟩
  rw [periodicOrbit_length, lengths, hL] at hb
  split at hb <;> omega

end FiniteTransformationPowersTest
