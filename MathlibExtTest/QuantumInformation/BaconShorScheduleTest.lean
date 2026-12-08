/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.BaconShorSchedule

/-! # Clients of the Bacon–Shor schedule -/

open MathlibExt.Quantum.PauliXZ
open MathlibExt.Quantum.PauliXZ.BaconShor

-- Smallest allowed square: test the actual matrix detector at a nonzero time.
private theorem sideTwo_detector :
    ∃ D : Finset (ℕ × GridCheck), IsDetector 2 (schedule 2) D ∧ detectorWeight D ≤ 20 ∧
      (1, 1) ∈ detectorSupport D ∧ ∀ e ∈ D, 9 ≤ e.1 ∧ e.1 ≤ 16 :=
  (schedule_spec 2 (by decide)).2.2.2.2.2 9 (1, 1) (by
    unfold InSquare
    decide)

-- A truncated pattern has different rounds 0 and 2, with a later coverage window.
private theorem sideThree_rounds_differ : schedule 3 0 ≠ schedule 3 2 :=
  (schedule_spec 3 (by decide)).2.2.2.1

private theorem sideThree_check_window :
    ∃ t, 7 ≤ t ∧ t < 11 ∧ GridCheck.v 1 2 ∈ schedule 3 t :=
  (schedule_spec 3 (by decide)).2.2.2.2.1 (.v 1 2) (by
    unfold GridCheck.Valid
    decide) 7

private theorem sideTwo_rejects_outside_check :
    GridCheck.Measured 2 (.h 0 1) ∧ GridCheck.h 0 1 ∉ schedule 2 2 := by decide

private theorem sideTwo_horizontal_check_rounds :
    GridCheck.h 0 0 ∈ schedule 2 0 ∧ GridCheck.h 0 0 ∉ schedule 2 2 := by decide

private theorem sideOne_uncovered (D : Finset (ℕ × GridCheck)) (hD : IsDetector 1 (schedule 1) D) :
    (0, 0) ∉ detectorSupport D := by
  intro h
  obtain ⟨⟨t, e⟩, he, _⟩ := Finset.mem_biUnion.mp h
  have hv := (mem_schedule.mp (hD.1 (t, e) he)).1
  cases e <;> simp only [GridCheck.Valid, Nat.cast_one] at hv <;> omega

private theorem two_event_weight : detectorWeight ({(0, GridCheck.h 0 0), (1, GridCheck.v 0 0)} :
    Finset (ℕ × GridCheck)) = 4 := by
  rw [detectorWeight_eq_twice_card]
  decide

/-- Checks drawn in each round of Fig. 2 on the five-by-five lattice. -/
private def figure2Round : Fin 4 → Finset GridCheck
  | 0 => {.h 0 0, .h 1 0, .h 2 0, .h 3 0, .h 4 0, .h 0 3, .h 1 3, .h 2 3, .h 3 3, .h 4 3,
      .h 3 1, .h 1 2}
  | 1 => {.v 0 0, .v 0 1, .v 0 2, .v 0 3, .v 0 4, .v 3 0, .v 3 1, .v 3 2, .v 3 3, .v 3 4,
      .v 1 1, .v 2 3}
  | 2 => {.h 0 1, .h 1 1, .h 2 1, .h 3 1, .h 4 1, .h 0 2, .h 1 2, .h 2 2, .h 3 2, .h 4 2,
      .h 3 0, .h 1 3}
  | 3 => {.v 1 0, .v 1 1, .v 1 2, .v 1 3, .v 1 4, .v 2 0, .v 2 1, .v 2 2, .v 2 3, .v 2 4,
      .v 0 1, .v 3 3}

private theorem sideFive_figure (k : Fin 4) : schedule 5 k = figure2Round k := by
  revert k
  decide +kernel

/-- Checks with all qubits in rows `0..6` (the legible part of the `9 × 9` figure). -/
private def topRows : GridCheck → Bool
  | .h r _ => decide (r ≤ 6)
  | .v r _ => decide (r + 1 ≤ 6)

/-- Round 0 of the `9 × 9` figure, qubit rows `0..6`: edge columns 0, 3, 4, 7 in every row, plus
columns 2 and 6 in rows 1 and 5, and columns 1 and 5 in row 3. -/
private def figure4Round0Top : Finset GridCheck :=
  ((({0, 2, 4, 6} : Finset ℤ) ×ˢ ({0, 3, 4, 7} : Finset ℤ)) ∪
    (({1, 5} : Finset ℤ) ×ˢ ({0, 2, 3, 4, 6, 7} : Finset ℤ)) ∪
    (({3} : Finset ℤ) ×ˢ ({0, 1, 3, 4, 5, 7} : Finset ℤ))).image fun p => GridCheck.h p.1 p.2

/-- Round 1 of the `9 × 9` figure, qubit rows `0..6`: edge rows 0, 3, 4 completely, plus columns
1 and 5 on edge rows 1 and 5, and columns 3 and 7 on edge row 2 (edge row 6 vertical checks fall
outside the `topRows` filter). -/
private def figure4Round1Top : Finset GridCheck :=
  ((({0, 3, 4} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)) ∪
    (({1, 5} : Finset ℤ) ×ˢ ({1, 5} : Finset ℤ)) ∪
    (({2} : Finset ℤ) ×ˢ ({3, 7} : Finset ℤ))).image fun p => GridCheck.v p.1 p.2

private theorem sideNine_roundZero :
    (schedule 9 0).filter (fun e => topRows e = true) = figure4Round0Top := by
  decide +kernel

private theorem sideNine_roundOne :
    (schedule 9 1).filter (fun e => topRows e = true) = figure4Round1Top := by
  decide +kernel

-- A horizontal and a vertical check can anticommute when they share exactly one endpoint.
private theorem crossing_anticommutes : ¬ Commute ((GridCheck.h 0 0).operator 2) ((GridCheck.v 0 0).operator 2) := by
  simp only [GridCheck.operator, commute_pauliXZ_iff, zero_dotProduct]
  decide

-- Alternating single-qubit labels gives zero total label, despite the cross dot product.
private theorem alternating_labels_product :
    let x : Fin 1 → ZMod 2 := 1
    let ops := [pauliXZ 0 x, pauliXZ x 0, pauliXZ 0 x, pauliXZ x 0]
    ∃ z : ℂ, z ≠ 0 ∧ ops.prod = z • pauliXZ (0 : Fin 1 → ZMod 2) 0 := by
  dsimp only
  let labels : List ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :=
    [(0, 1), (1, 0), (0, 1), (1, 0)]
  have hzero : labels.sum = 0 := by decide +revert
  have h := list_prod_pauliXZ labels
  rw [hzero] at h
  exact h

private theorem sideThree_round_valid : (GridCheck.v 0 2).Valid 3 :=
  (schedule_spec 3 (by decide)).1 1 (.v 0 2) (by decide)

private theorem sideThree_round_commutes : Commute ((GridCheck.v 0 0).operator 3) ((GridCheck.v 0 2).operator 3) :=
  (schedule_spec 3 (by decide)).2.1 1 (.v 0 0) (.v 0 2) (by decide) (by decide)

private theorem sideThree_periodic : schedule 3 12 = schedule 3 8 :=
  (schedule_spec 3 (by decide)).2.2.1 8

private theorem no_shorter_period {d p : ℕ} (hd : 2 ≤ d) (hp : 0 < p)
    (hperiod : ∀ t, schedule d (t + p) = schedule d t) : 4 ≤ p := by
  have hfour := (schedule_spec d hd).2.2.1
  have hdiff := (schedule_spec d hd).2.2.2.1
  by_contra h
  have hsmall : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl | rfl
  · exact hdiff ((hperiod 1).trans (hperiod 0)).symm
  · exact hdiff (hperiod 0).symm
  · exact hdiff (((hperiod 3).trans (hperiod 0)).symm.trans (hfour 2))
