/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.MultiControlledNot

/-!
# Tests: multi-controlled NOT
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

#print axioms mcnotIndex_singleton
#print axioms mcnotIndex_pair
#print axioms qBit_mcnotIndex_of_ne
#print axioms qBit_mcnotIndex_self
#print axioms mcnotIndex_mcnotIndex
#print axioms mcnotGates_wellFormed
#print axioms mcnotGates_length
#print axioms mcnotGates_length_le
#print axioms applyCircuit_mcnotGates
#print axioms applyCircuit_mcnotGates_single
#print axioms applyCircuit_mcnotGates_eq_zero_of_ancilla

/-- One Toffoli step on a basis state, from the single-state action and a
decided index computation. -/
private theorem toffoli_step (N a b c : ℕ) (s out : Fin (2 ^ N)) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haN : a < N) (hbN : b < N) (hcN : c < N)
    (hidx : toffoliIndex N a b c s = out) :
    applyCircuit N (toffoliGates a b c) (Pi.single s 1) = Pi.single out 1 := by
  rw [applyCircuit_toffoliGates_single hab hac hbc haN hbN hcN s, hidx]

/-- Unfolds: with controls `[5,0,3]`, target `1` and ancilla `[2]` the ladder
is the outer Toffoli pair around the inner Toffoli; two controls give the
Toffoli list, one control the CNOT, and no control the empty list. -/
theorem mcnotGates_unfold_check :
    mcnotGates [5, 0, 3] 1 [2] =
        toffoliGates 5 0 2 ++ (toffoliGates 2 3 1 ++ toffoliGates 5 0 2) ∧
      mcnotGates [0, 1] 2 [] = toffoliGates 0 1 2 ∧
      mcnotGates [2] 0 [] = [controlledGate xGate 2 0] ∧
      mcnotGates [] 0 [] = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- At `N = 5` with controls `[0,1,2]`, target `4` and ancilla `[3]`: every
basis state with qubit `3` clear maps to the basis state with qubit `4`
flipped exactly when all controls read `1` (swapping `7` and `23`), and the
ancilla still reads `0` afterwards. -/
theorem mcnot_three_control_clean_action (s : Fin (2 ^ 5))
    (hs : qBit 3 s.val = 0) :
    applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single s 1) =
        Pi.single (if s = 7 then 23 else if s = 23 then 7 else s) 1 ∧
      qBit 3 (mcnotIndex 5 [0, 1, 2] 4 s).val = 0 := by
  have hidx : ∀ t : Fin (2 ^ 5), qBit 3 t.val = 0 →
      mcnotIndex 5 [0, 1, 2] 4 t =
        (if t = 7 then 23 else if t = 23 then 7 else t) := by
    decide
  have hanc : ∀ t : Fin (2 ^ 5), qBit 3 t.val = 0 →
      qBit 3 (mcnotIndex 5 [0, 1, 2] 4 t).val = 0 := by
    decide
  have hne : ([0, 1, 2] : List ℕ) ≠ [] := by decide
  have hws : ([3] : List ℕ).length = [0, 1, 2].length - 2 := by decide
  have hnd : ([0, 1, 2] ++ 4 :: [3]).Nodup := by decide
  have hN : ∀ q ∈ [0, 1, 2] ++ 4 :: [3], q < 5 := by decide
  have hsclean : ∀ w ∈ ([3] : List ℕ), qBit w s.val = 0 := by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    exact hs
  have hsingle := applyCircuit_mcnotGates_single (N := 5) (ctrls := [0, 1, 2])
    (ws := [3]) (t := 4) hne hws hnd hN s hsclean
  rw [hsingle]
  refine ⟨?_, hanc s hs⟩
  rw [hidx s hs]

/-- At `N = 7` with controls `[0,1,2,3]`, target `6` and clean ancillas
`[4,5]`: `15` and `79` swap, while `7` (control `3` clear) and `11`
(control `2` clear) are fixed. -/
theorem mcnot_four_control_action :
    applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 15 1) =
        Pi.single 79 1 ∧
      applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 79 1) =
        Pi.single 15 1 ∧
      applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 7 1) =
        Pi.single 7 1 ∧
      applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 11 1) =
        Pi.single 11 1 := by
  have hne : ([0, 1, 2, 3] : List ℕ) ≠ [] := by decide
  have hws : ([4, 5] : List ℕ).length = [0, 1, 2, 3].length - 2 := by decide
  have hnd : ([0, 1, 2, 3] ++ 6 :: [4, 5]).Nodup := by decide
  have hN : ∀ q ∈ [0, 1, 2, 3] ++ 6 :: [4, 5], q < 7 := by decide
  have hbase : ∀ s : Fin (2 ^ 7), (∀ w ∈ ([4, 5] : List ℕ), qBit w s.val = 0) →
      applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single s 1) =
        Pi.single (mcnotIndex 7 [0, 1, 2, 3] 6 s) 1 :=
    fun s hs => applyCircuit_mcnotGates_single (N := 7) (ctrls := [0, 1, 2, 3])
      (ws := [4, 5]) (t := 6) hne hws hnd hN s hs
  have hs15 : ∀ w ∈ ([4, 5] : List ℕ), qBit w (15 : Fin (2 ^ 7)).val = 0 := by
    decide
  have hs79 : ∀ w ∈ ([4, 5] : List ℕ), qBit w (79 : Fin (2 ^ 7)).val = 0 := by
    decide
  have hs7 : ∀ w ∈ ([4, 5] : List ℕ), qBit w (7 : Fin (2 ^ 7)).val = 0 := by
    decide
  have hs11 : ∀ w ∈ ([4, 5] : List ℕ), qBit w (11 : Fin (2 ^ 7)).val = 0 := by
    decide
  have i15 : mcnotIndex 7 [0, 1, 2, 3] 6 15 = 79 := by decide
  have i79 : mcnotIndex 7 [0, 1, 2, 3] 6 79 = 15 := by decide
  have i7 : mcnotIndex 7 [0, 1, 2, 3] 6 7 = 7 := by decide
  have i11 : mcnotIndex 7 [0, 1, 2, 3] 6 11 = 11 := by decide
  rw [hbase 15 hs15, hbase 79 hs79, hbase 7 hs7, hbase 11 hs11, i15, i79, i7, i11]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- At `N = 6` with out-of-order controls `[5,0,3]`, target `1`, ancilla `[2]`
and spare qubit `4`: `41` goes to `43`, `57` (spare bit set) to `59`, and
`40` (control `0` clear) is fixed. -/
theorem mcnot_out_of_order_action :
    applyCircuit 6 (mcnotGates [5, 0, 3] 1 [2]) (Pi.single 41 1) =
        Pi.single 43 1 ∧
      applyCircuit 6 (mcnotGates [5, 0, 3] 1 [2]) (Pi.single 57 1) =
        Pi.single 59 1 ∧
      applyCircuit 6 (mcnotGates [5, 0, 3] 1 [2]) (Pi.single 40 1) =
        Pi.single 40 1 := by
  have hne : ([5, 0, 3] : List ℕ) ≠ [] := by decide
  have hws : ([2] : List ℕ).length = [5, 0, 3].length - 2 := by decide
  have hnd : ([5, 0, 3] ++ 1 :: [2]).Nodup := by decide
  have hN : ∀ q ∈ [5, 0, 3] ++ 1 :: [2], q < 6 := by decide
  have hbase : ∀ s : Fin (2 ^ 6), (∀ w ∈ ([2] : List ℕ), qBit w s.val = 0) →
      applyCircuit 6 (mcnotGates [5, 0, 3] 1 [2]) (Pi.single s 1) =
        Pi.single (mcnotIndex 6 [5, 0, 3] 1 s) 1 :=
    fun s hs => applyCircuit_mcnotGates_single (N := 6) (ctrls := [5, 0, 3])
      (ws := [2]) (t := 1) hne hws hnd hN s hs
  have hs41 : ∀ w ∈ ([2] : List ℕ), qBit w (41 : Fin (2 ^ 6)).val = 0 := by decide
  have hs57 : ∀ w ∈ ([2] : List ℕ), qBit w (57 : Fin (2 ^ 6)).val = 0 := by decide
  have hs40 : ∀ w ∈ ([2] : List ℕ), qBit w (40 : Fin (2 ^ 6)).val = 0 := by decide
  have i41 : mcnotIndex 6 [5, 0, 3] 1 41 = 43 := by decide
  have i57 : mcnotIndex 6 [5, 0, 3] 1 57 = 59 := by decide
  have i40 : mcnotIndex 6 [5, 0, 3] 1 40 = 40 := by decide
  rw [hbase 41 hs41, hbase 57 hs57, hbase 40 hs40, i41, i57, i40]
  exact ⟨rfl, rfl, rfl⟩

/-- At `N = 5` with controls `[0,1,2]`, target `4` and ancilla `[3]`, a set
ancilla breaks the ladder: from `12` the circuit reaches `28` while the index
map fixes `12`, and from `15` the circuit fixes `15` while the index map
reaches `31`. Every step uses only Toffoli actions. -/
theorem mcnot_dirty_ancilla_check :
    applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 12 1) =
        Pi.single 28 1 ∧
      mcnotIndex 5 [0, 1, 2] 4 12 = 12 ∧
      applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 12 1) ≠
        Pi.single (mcnotIndex 5 [0, 1, 2] 4 12) 1 ∧
      applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 15 1) =
        Pi.single 15 1 ∧
      mcnotIndex 5 [0, 1, 2] 4 15 = 31 := by
  have hunfold : mcnotGates [0, 1, 2] 4 [3] =
      toffoliGates 0 1 3 ++ (toffoliGates 3 2 4 ++ toffoliGates 0 1 3) := rfl
  have step12a := toffoli_step 5 0 1 3 12 12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have step12b := toffoli_step 5 3 2 4 12 28 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have step12c := toffoli_step 5 0 1 3 28 28 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have out12 : applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 12 1) =
      Pi.single 28 1 := by
    rw [hunfold, applyCircuit_append, applyCircuit_append, step12a, step12b,
      step12c]
  have idx12 : mcnotIndex 5 [0, 1, 2] 4 12 = 12 := by decide
  have h1228 : (12 : Fin (2 ^ 5)) ≠ 28 := by decide
  have ne12 : applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 12 1) ≠
      Pi.single (mcnotIndex 5 [0, 1, 2] 4 12) 1 := by
    rw [out12, idx12]
    intro hcon
    have h12 := congrFun hcon (12 : Fin (2 ^ 5))
    rw [Pi.single_eq_of_ne h1228 1, Pi.single_eq_same] at h12
    exact zero_ne_one h12
  have step15a := toffoli_step 5 0 1 3 15 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have step15b := toffoli_step 5 3 2 4 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have step15c := toffoli_step 5 0 1 3 7 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have out15 : applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 15 1) =
      Pi.single 15 1 := by
    rw [hunfold, applyCircuit_append, applyCircuit_append, step15a, step15b,
      step15c]
  have idx15 : mcnotIndex 5 [0, 1, 2] 4 15 = 31 := by decide
  exact ⟨out12, idx12, ne12, out15, idx15⟩

/-- At `N = 7` with controls `[0,1,2,3]`, target `6` and ancillas `[4,5]`,
dirty ancillas break the depth-two ladder: from `40` the circuit reaches
`104` while the index map fixes `40`, and from `31` the circuit fixes `31`
while the index map reaches `95`. Every step uses only Toffoli actions. -/
theorem mcnot_dirty_ancilla_depth2_check :
    applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 40 1) =
        Pi.single 104 1 ∧
      mcnotIndex 7 [0, 1, 2, 3] 6 40 = 40 ∧
      applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5]) (Pi.single 31 1) =
        Pi.single 31 1 ∧
      mcnotIndex 7 [0, 1, 2, 3] 6 31 = 95 := by
  have hunfold : mcnotGates [0, 1, 2, 3] 6 [4, 5] = toffoliGates 0 1 4 ++
      ((toffoliGates 4 2 5 ++ (toffoliGates 5 3 6 ++ toffoliGates 4 2 5)) ++
        toffoliGates 0 1 4) := rfl
  have sA40 := toffoli_step 7 0 1 4 40 40 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sC40 := toffoli_step 7 4 2 5 40 40 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sD40 := toffoli_step 7 5 3 6 40 104 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sC40b := toffoli_step 7 4 2 5 104 104 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sA40b := toffoli_step 7 0 1 4 104 104 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have out40 : applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5])
      (Pi.single 40 1) = Pi.single 104 1 := by
    rw [hunfold, applyCircuit_append, applyCircuit_append, applyCircuit_append,
      applyCircuit_append, sA40, sC40, sD40, sC40b, sA40b]
  have idx40 : mcnotIndex 7 [0, 1, 2, 3] 6 40 = 40 := by decide
  have sA31 := toffoli_step 7 0 1 4 31 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sC31 := toffoli_step 7 4 2 5 15 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sD31 := toffoli_step 7 5 3 6 15 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sC31b := toffoli_step 7 4 2 5 15 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have sA31b := toffoli_step 7 0 1 4 15 31 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have out31 : applyCircuit 7 (mcnotGates [0, 1, 2, 3] 6 [4, 5])
      (Pi.single 31 1) = Pi.single 31 1 := by
    rw [hunfold, applyCircuit_append, applyCircuit_append, applyCircuit_append,
      applyCircuit_append, sA31, sC31, sD31, sC31b, sA31b]
  have idx31 : mcnotIndex 7 [0, 1, 2, 3] 6 31 = 95 := by decide
  exact ⟨out40, idx40, out31, idx31⟩

/-- At `N = 3`, one control above the target acts as CNOT: `4` (control set)
goes to `5` and `1` (control clear) is fixed. With no control the index map
flips the target while the empty circuit fixes the basis state. -/
theorem mcnot_single_and_empty_check :
    applyCircuit 3 (mcnotGates [2] 0 []) (Pi.single 4 1) = Pi.single 5 1 ∧
      applyCircuit 3 (mcnotGates [2] 0 []) (Pi.single 1 1) = Pi.single 1 1 ∧
      mcnotIndex 1 [] 0 0 = 1 ∧
      applyCircuit 1 (mcnotGates [] 0 []) (Pi.single 0 1) = Pi.single 0 1 := by
  have hne : ([2] : List ℕ) ≠ [] := by decide
  have hws : ([] : List ℕ).length = [2].length - 2 := by decide
  have hnd : ([2] ++ 0 :: ([] : List ℕ)).Nodup := by decide
  have hN : ∀ q ∈ [2] ++ 0 :: ([] : List ℕ), q < 3 := by decide
  have hbase : ∀ s : Fin (2 ^ 3), (∀ w ∈ ([] : List ℕ), qBit w s.val = 0) →
      applyCircuit 3 (mcnotGates [2] 0 []) (Pi.single s 1) =
        Pi.single (mcnotIndex 3 [2] 0 s) 1 :=
    fun s hs => applyCircuit_mcnotGates_single (N := 3) (ctrls := [2])
      (ws := []) (t := 0) hne hws hnd hN s hs
  have hs4 : ∀ w ∈ ([] : List ℕ), qBit w (4 : Fin (2 ^ 3)).val = 0 := by decide
  have hs1 : ∀ w ∈ ([] : List ℕ), qBit w (1 : Fin (2 ^ 3)).val = 0 := by decide
  have i4 : mcnotIndex 3 [2] 0 4 = 5 := by decide
  have i1 : mcnotIndex 3 [2] 0 1 = 1 := by decide
  have iempty : mcnotIndex 1 [] 0 0 = 1 := by decide
  have hempty : applyCircuit 1 (mcnotGates [] 0 []) (Pi.single 0 1) =
      Pi.single 0 1 := rfl
  rw [hbase 4 hs4, hbase 1 hs1, i4, i1]
  exact ⟨rfl, rfl, iempty, hempty⟩

/-- At `N = 7`, every gate with controls `[0,1,2,3]`, target `6` and ancillas
`[4,5]` is well-formed; the list has `25` gates (by the count and by `rfl`),
`15` at three controls and `35` at five, within the stated linear bounds; and
with aliased controls `[0,0]` the CNOT on `(0,0)` appears but is ill-formed. -/
theorem mcnot_wellformed_lengths_check :
    (∀ g ∈ mcnotGates [0, 1, 2, 3] 6 [4, 5], QGateWellFormed 7 g) ∧
      (mcnotGates [0, 1, 2, 3] 6 [4, 5]).length = 25 ∧
      (mcnotGates [0, 1, 2, 3] 6 [4, 5]).length = 25 ∧
      (mcnotGates [0, 1, 2] 4 [3]).length = 15 ∧
      15 ≤ 20 * (3 - 2) ∧
      (mcnotGates [0, 1, 2, 3, 4] 8 [5, 6, 7]).length = 35 ∧
      35 ≤ 20 * (5 - 2) ∧
      controlledGate xGate 0 0 ∈ mcnotGates [0, 0] 1 [] ∧
      ¬ QGateWellFormed 2 (controlledGate xGate 0 0) := by
  have hnd : ([0, 1, 2, 3] ++ 6 :: [4, 5]).Nodup := by decide
  have hN : ∀ q ∈ [0, 1, 2, 3] ++ 6 :: [4, 5], q < 7 := by decide
  have hwf := mcnotGates_wellFormed (N := 7) (ctrls := [0, 1, 2, 3])
    (ws := [4, 5]) (t := 6) hnd hN
  have h2k4 : 2 ≤ ([0, 1, 2, 3] : List ℕ).length := by decide
  have hsk4 : ([4, 5] : List ℕ).length = [0, 1, 2, 3].length - 2 := by decide
  have hlen4 :=
    mcnotGates_length (ctrls := [0, 1, 2, 3]) (ws := [4, 5]) 6 h2k4 hsk4
  have h25 : (mcnotGates [0, 1, 2, 3] 6 [4, 5]).length = 25 := by
    rw [hlen4]
    decide
  have h25rfl : (mcnotGates [0, 1, 2, 3] 6 [4, 5]).length = 25 := rfl
  have h2k3 : 2 ≤ ([0, 1, 2] : List ℕ).length := by decide
  have hsk3 : ([3] : List ℕ).length = [0, 1, 2].length - 2 := by decide
  have hlen3 := mcnotGates_length (ctrls := [0, 1, 2]) (ws := [3]) 4 h2k3 hsk3
  have h15 : (mcnotGates [0, 1, 2] 4 [3]).length = 15 := by
    rw [hlen3]
    decide
  have h2k5 : 2 ≤ ([0, 1, 2, 3, 4] : List ℕ).length := by decide
  have hsk5 : ([5, 6, 7] : List ℕ).length = [0, 1, 2, 3, 4].length - 2 := by
    decide
  have hlen5 :=
    mcnotGates_length (ctrls := [0, 1, 2, 3, 4]) (ws := [5, 6, 7]) 8 h2k5 hsk5
  have h35 : (mcnotGates [0, 1, 2, 3, 4] 8 [5, 6, 7]).length = 35 := by
    rw [hlen5]
    decide
  have hmem : controlledGate xGate 0 0 ∈ mcnotGates [0, 0] 1 [] := by
    simp [mcnotGates, mcnotLadder, toffoliGates]
  have hnwf : ¬ QGateWellFormed 2 (controlledGate xGate 0 0) := by
    intro h
    exact absurd h.1 (by decide)
  refine ⟨hwf, h25, h25rfl, h15, by decide, h35, by decide, hmem, hnwf⟩

/-- At `N = 5` with controls `[0,1,2]`, target `4` and ancilla `[3]`: the
basis state `7` (ancilla clear) has no amplitude at `15` (ancilla set) after
the circuit, since dirty indices vanish. -/
theorem mcnot_ancilla_return_check :
    applyCircuit 5 (mcnotGates [0, 1, 2] 4 [3]) (Pi.single 7 1) 15 = 0 := by
  have hne : ([0, 1, 2] : List ℕ) ≠ [] := by decide
  have hws : ([3] : List ℕ).length = [0, 1, 2].length - 2 := by decide
  have hnd : ([0, 1, 2] ++ 4 :: [3]).Nodup := by decide
  have hN : ∀ q ∈ [0, 1, 2] ++ 4 :: [3], q < 5 := by decide
  have hψ : ∀ s : Fin (2 ^ 5), (∃ w ∈ ([3] : List ℕ), qBit w s.val = 1) →
      (Pi.single (7 : Fin (2 ^ 5)) 1 : Fin (2 ^ 5) → ℂ) s = 0 := by
    intro s hs
    by_cases h : s = 7
    · subst h
      exact absurd hs (by decide)
    · rw [Pi.single_apply, ite_eq_right h]
  have hs : ∃ w ∈ ([3] : List ℕ), qBit w (15 : Fin (2 ^ 5)).val = 1 := by
    decide
  exact applyCircuit_mcnotGates_eq_zero_of_ancilla (N := 5) (ctrls := [0, 1, 2])
    (ws := [3]) (t := 4) hne hws hnd hN _ hψ 15 hs

/-- At `N = 2` with control `[0]` and target `0`, the index map sends both `1`
and `0` to `0`: with the target among the controls it is not injective. -/
theorem mcnot_target_in_controls_check :
    mcnotIndex 2 [0] 0 1 = 0 ∧ mcnotIndex 2 [0] 0 0 = 0 := by
  exact ⟨by decide, by decide⟩

/-- The index map agrees with the Toffoli map on `[0,1]` and the CNOT map on
`[0]`: `mcnotIndex 3 [0,1] 2 3 = 7` and `mcnotIndex 3 [0] 2 1 = 5`. -/
theorem mcnot_index_bridges_check :
    mcnotIndex 3 [0, 1] 2 3 = 7 ∧ mcnotIndex 3 [0] 2 1 = 5 ∧
      mcnotIndex 3 [0, 1] 2 = toffoliIndex 3 0 1 2 ∧
      mcnotIndex 3 [0] 2 = cnotIndex 3 0 2 := by
  exact ⟨by decide, by decide, mcnotIndex_pair 3 0 1 2,
    mcnotIndex_singleton 3 0 2⟩

end Cslib.Complexity.Classes.Tests
