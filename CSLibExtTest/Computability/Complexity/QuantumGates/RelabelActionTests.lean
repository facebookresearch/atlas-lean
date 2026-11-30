/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# Tests: action of relabeled gates
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QuantumGates

set_option autoImplicit false

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QuantumGates

#print axioms qBit_relabelView
#print axioms qBit_relabelInsert_self
#print axioms qBit_relabelInsert_of_forall_ne
#print axioms relabelView_relabelInsert
#print axioms relabelInsert_relabelView
#print axioms relabelInsert_relabelInsert
#print axioms relabelView_relabelInsert_of_disjoint
#print axioms applyGate_relabelGate
#print axioms applyCircuit_map_relabelGate
#print axioms bijective_relabelView_family

private theorem hinj_swap2 : ∀ a b, a < 2 → b < 2 → a ≠ b →
    (fun q => 1 - q) a ≠ (fun q => 1 - q) b := by
  intro a b ha hb hab
  have hdisj : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem hpi_swap2 : ∀ a, a < 2 → (fun q => 1 - q) a < 2 := by
  intro a ha
  have hdisj : a = 0 ∨ a = 1 := by omega
  rcases hdisj with rfl | rfl <;> decide

private theorem hinj214 : ∀ a b, a < 2 → b < 2 → a ≠ b →
    (fun q => 3 - 2 * q) a ≠ (fun q => 3 - 2 * q) b := by
  intro a b ha hb hab
  have hdisj : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem hpi214 : ∀ a, a < 2 → (fun q => 3 - 2 * q) a < 4 := by
  intro a ha
  have hdisj : a = 0 ∨ a = 1 := by omega
  rcases hdisj with rfl | rfl <;> decide

private theorem hinj_off : ∀ a b, a < 2 → b < 2 → a ≠ b →
    (fun q => q + 2) a ≠ (fun q => q + 2) b := by
  intro a b _ _ hab
  show a + 2 ≠ b + 2
  omega

private theorem hpi_off : ∀ a, a < 2 → (fun q => q + 2) a < 4 := by
  intro a ha
  show a + 2 < 4
  omega

private theorem hg1 : QGateWellFormed 2 (0, 1, cnotLowEntries) := by
  have heq : (0, 1, cnotLowEntries) = controlledGate xGate 0 1 := by
    simp [controlledGate, cnotLowEntries]
  rw [heq]
  exact controlledGate_wellFormed xGate xGate_unitary (by decide)
    (by decide) (by decide)

private theorem hg2 : QGateWellFormed 2 (embeddedGate xGate 0 1) :=
  embeddedGate_wellFormed xGate xGate_unitary (by decide)
    (by decide) (by decide)

private theorem hgsA : ∀ g ∈
    [(0, 1, cnotLowEntries), embeddedGate xGate 0 1], QGateWellFormed 2 g := by
  intro g hg
  simp at hg
  rcases hg with rfl | rfl
  · exact hg1
  · exact hg2

private theorem hgsArev : ∀ g ∈
    [(0, 1, cnotLowEntries), embeddedGate xGate 0 1].reverse,
    QGateWellFormed 2 g := by
  intro g hg
  simp at hg
  rcases hg with rfl | rfl
  · exact hg2
  · exact hg1

private theorem g1_action (ψ : Fin (2 ^ 2) → ℂ) (s : Fin (2 ^ 2)) :
    applyGate 2 (0, 1, cnotLowEntries) ψ s = ψ (cnotIndex 2 0 1 s) := by
  have heq : (0, 1, cnotLowEntries) = controlledGate xGate 0 1 := by
    simp [controlledGate, cnotLowEntries]
  rw [heq]
  exact applyGate_cnot (by decide) (by decide) (by decide) ψ s

private theorem g2_action (ψ : Fin (2 ^ 2) → ℂ) (s : Fin (2 ^ 2)) :
    applyGate 2 (embeddedGate xGate 0 1) ψ s = ψ (flipBit 2 0 s) :=
  applyGate_embeddedGate_xGate (by decide) (by decide) (by decide) ψ s

private theorem fin2_one_of_add (b : Fin 2) (h : b + 1 = 0) : b = 1 := by
  revert h; fin_cases b <;> decide

private theorem cnot01_bit0 (s : Fin (2 ^ 2)) :
    qBit 0 (cnotIndex 2 0 1 s).val = qBit 0 s.val := by
  unfold cnotIndex
  by_cases hc : qBit 0 s.val = 1
  · rw [ite_eq_left hc]
    exact qBit_flipBit_of_ne (by decide : (0 : ℕ) ≠ 1) s
  · rw [ite_eq_right hc]

private theorem qBit2_eq_qBit0_div4 (u : ℕ) : qBit 2 u = qBit 0 (u / 4) := by
  apply Fin.ext
  simp only [qBit, Nat.div_one, show (2 : ℕ) ^ 2 = 4 from rfl,
    show (2 : ℕ) ^ 0 = 1 from rfl]

private theorem qBit3_eq_qBit1_div4 (u : ℕ) : qBit 3 u = qBit 1 (u / 4) := by
  apply Fin.ext
  simp only [qBit, show (2 : ℕ) ^ 3 = 8 from rfl,
    show (2 : ℕ) ^ 1 = 2 from rfl]
  omega

private theorem insert_offset_mod4 (s : Fin (2 ^ 2)) (u : Fin (2 ^ 4)) :
    (relabelInsert 2 (fun q => q + 2) s u).val % 4 = u.val % 4 := by
  have hne0 : ∀ q, q < 2 → (fun q => q + 2) q ≠ 0 := by
    intro q hq
    show q + 2 ≠ 0
    omega
  have hne1 : ∀ q, q < 2 → (fun q => q + 2) q ≠ 1 := by
    intro q hq
    show q + 2 ≠ 1
    omega
  have h0 := qBit_relabelInsert_of_forall_ne (s := s) (u := u) (p := 0) hne0
  have h1 := qBit_relabelInsert_of_forall_ne (s := s) (u := u) (p := 1) hne1
  have v0 := congrArg Fin.val h0
  have v1 := congrArg Fin.val h1
  simp only [qBit, show (2 : ℕ) ^ 0 = 1 from rfl,
    show (2 : ℕ) ^ 1 = 2 from rfl, Nat.div_one] at v0 v1
  omega

private theorem insert_offset_div4 (s : Fin (2 ^ 2)) (u : Fin (2 ^ 4)) :
    (relabelInsert 2 (fun q => q + 2) s u).val / 4 = s.val := by
  have h2 := qBit_relabelInsert_self hinj_off hpi_off s u
    (by decide : (0 : ℕ) < 2)
  have h3 := qBit_relabelInsert_self hinj_off hpi_off s u
    (by decide : (1 : ℕ) < 2)
  have v2 := congrArg Fin.val h2
  have v3 := congrArg Fin.val h3
  simp only [qBit, show (2 : ℕ) ^ 2 = 4 from rfl,
    show (2 : ℕ) ^ 3 = 8 from rfl, show (2 : ℕ) ^ 0 = 1 from rfl,
    show (2 : ℕ) ^ 1 = 2 from rfl, Nat.div_one] at v2 v3
  have hs : s.val < 4 := by
    have h := s.isLt
    simp at h
    omega
  have hi : (relabelInsert 2 (fun q => q + 2) s u).val < 16 := by
    have h := (relabelInsert 2 (fun q => q + 2) s u).isLt
    simp at h
    omega
  omega

private theorem view_offset_eq_div4 (u : Fin (2 ^ 4)) :
    relabelView 2 (fun q => q + 2) u =
      ⟨u.val / 4, by
        have h := u.isLt
        simp at h
        omega⟩ := by
  apply fin_eq_of_qBit_eq
  intro k hk
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · have hv := qBit_relabelView 2 (fun q => q + 2) u
      (by decide : (0 : ℕ) < 2)
    have hd := qBit2_eq_qBit0_div4 u.val
    rw [hv]
    rw [hd]
  · have hv := qBit_relabelView 2 (fun q => q + 2) u
      (by decide : (1 : ℕ) < 2)
    have hd := qBit3_eq_qBit1_div4 u.val
    rw [hv]
    rw [hd]

private theorem applyGate_zero (N : ℕ) (g : QGate) (s : Fin (2 ^ N)) :
    applyGate N g 0 s = 0 := by
  simp [applyGate]

private theorem applyCircuit_gsA_zero (v : Fin (2 ^ 2)) :
    applyCircuit 2 [(0, 1, cnotLowEntries), embeddedGate xGate 0 1]
      0 v = 0 := by
  show applyGate 2 (embeddedGate xGate 0 1)
    (applyGate 2 (0, 1, cnotLowEntries) 0) v = 0
  have h1 : applyGate 2 (0, 1, cnotLowEntries) 0 =
      (0 : Fin (2 ^ 2) → ℂ) := by
    funext s
    exact applyGate_zero 2 _ s
  rw [h1]
  exact applyGate_zero 2 _ v

private theorem insert_eq_zero_iff (u : Fin (2 ^ 4)) :
    relabelInsert 2 (fun q => 3 - 2 * q)
      (cnotIndex 2 0 1
        (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))) u =
      (0 : Fin (2 ^ 4)) ↔ u = (8 : Fin (2 ^ 4)) := by
  constructor
  · intro hy0
    have hne0 : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 0 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    have hne2 : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 2 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    have hu0 : qBit 0 u.val = 0 := by
      have h := qBit_relabelInsert_of_forall_ne
        (s := cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u)))
        (u := u) (p := 0) hne0
      rw [hy0] at h
      have hz : qBit 0 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hu2 : qBit 2 u.val = 0 := by
      have h := qBit_relabelInsert_of_forall_ne
        (s := cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u)))
        (u := u) (p := 2) hne2
      rw [hy0] at h
      have hz : qBit 2 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hx0 : qBit 0 (cnotIndex 2 0 1
        (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))).val = 0 := by
      have h := qBit_relabelInsert_self hinj214 hpi214
        (s := cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))) (u := u)
        (by decide : (0 : ℕ) < 2)
      rw [hy0] at h
      have hz : qBit 3 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hx1 : qBit 1 (cnotIndex 2 0 1
        (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))).val = 0 := by
      have h := qBit_relabelInsert_self hinj214 hpi214
        (s := cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))) (u := u)
        (by decide : (1 : ℕ) < 2)
      rw [hy0] at h
      have hz : qBit 1 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hw0 : qBit 0 (flipBit 2 0
        (relabelView 2 (fun q => 3 - 2 * q) u)).val = 0 := by
      have hpre := cnot01_bit0
        (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))
      rw [hx0] at hpre
      exact hpre.symm
    have hv0 : qBit 0 (relabelView 2 (fun q => 3 - 2 * q) u).val = 1 := by
      have hflip := qBit_flipBit_self (N := 2) (q := 0)
        (by decide : (0 : ℕ) < 2)
        (relabelView 2 (fun q => 3 - 2 * q) u)
      rw [hw0] at hflip
      exact fin2_one_of_add _ hflip.symm
    have hxw : cnotIndex 2 0 1
        (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u)) =
        flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u) := by
      unfold cnotIndex
      have hne : ¬ qBit 0 (flipBit 2 0
          (relabelView 2 (fun q => 3 - 2 * q) u)).val = 1 := by
        rw [hw0]
        decide
      rw [ite_eq_right hne]
    have hv1 : qBit 1 (relabelView 2 (fun q => 3 - 2 * q) u).val = 0 := by
      have hw1 : qBit 1 (flipBit 2 0
          (relabelView 2 (fun q => 3 - 2 * q) u)).val = 0 := by
        rw [← hxw]
        exact hx1
      have hpre := qBit_flipBit_of_ne (N := 2) (q := 0) (k := 1)
        (by decide : (1 : ℕ) ≠ 0)
        (relabelView 2 (fun q => 3 - 2 * q) u)
      rw [hw1] at hpre
      exact hpre.symm
    have hu3 : qBit 3 u.val = 1 := by
      have hv := qBit_relabelView 2 (fun q => 3 - 2 * q) u
        (by decide : (0 : ℕ) < 2)
      rw [hv0] at hv
      exact hv.symm
    have hu1 : qBit 1 u.val = 0 := by
      have hv := qBit_relabelView 2 (fun q => 3 - 2 * q) u
        (by decide : (1 : ℕ) < 2)
      rw [hv1] at hv
      exact hv.symm
    apply fin_eq_of_qBit_eq
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · rw [hu0]
      decide
    · rw [hu1]
      decide
    · rw [hu2]
      decide
    · rw [hu3]
      decide
  · intro hu8
    rw [hu8]
    have hv : relabelView 2 (fun q => 3 - 2 * q) (8 : Fin (2 ^ 4)) =
        (1 : Fin (2 ^ 2)) := by decide
    have hw : flipBit 2 0 (1 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) := by decide
    have hx : cnotIndex 2 0 1 (0 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) := by
      decide
    rw [hv, hw, hx]
    apply fin_eq_of_qBit_eq
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 0 := by
        intro q hq
        have hdisj : q = 0 ∨ q = 1 := by omega
        rcases hdisj with rfl | rfl <;> decide
      rw [qBit_relabelInsert_of_forall_ne _ _ hne]
      decide
    · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
        (by decide : (1 : ℕ) < 2)]
      decide
    · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 2 := by
        intro q hq
        have hdisj : q = 0 ∨ q = 1 := by omega
        rcases hdisj with rfl | rfl <;> decide
      rw [qBit_relabelInsert_of_forall_ne _ _ hne]
      decide
    · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
        (by decide : (0 : ℕ) < 2)]
      decide

private theorem insert_eq_zero_iff10 (u : Fin (2 ^ 4)) :
    relabelInsert 2 (fun q => 3 - 2 * q)
      (flipBit 2 0
        (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))) u =
      (0 : Fin (2 ^ 4)) ↔ u = (10 : Fin (2 ^ 4)) := by
  constructor
  · intro hy0
    have hne0 : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 0 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    have hne2 : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 2 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    have hu0 : qBit 0 u.val = 0 := by
      have h := qBit_relabelInsert_of_forall_ne
        (s := flipBit 2 0
          (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u)))
        (u := u) (p := 0) hne0
      rw [hy0] at h
      have hz : qBit 0 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hu2 : qBit 2 u.val = 0 := by
      have h := qBit_relabelInsert_of_forall_ne
        (s := flipBit 2 0
          (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u)))
        (u := u) (p := 2) hne2
      rw [hy0] at h
      have hz : qBit 2 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hx0 : qBit 0 (flipBit 2 0
        (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))).val = 0 := by
      have h := qBit_relabelInsert_self hinj214 hpi214
        (s := flipBit 2 0
          (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))) (u := u)
        (by decide : (0 : ℕ) < 2)
      rw [hy0] at h
      have hz : qBit 3 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hx1 : qBit 1 (flipBit 2 0
        (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))).val = 0 := by
      have h := qBit_relabelInsert_self hinj214 hpi214
        (s := flipBit 2 0
          (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))) (u := u)
        (by decide : (1 : ℕ) < 2)
      rw [hy0] at h
      have hz : qBit 1 ((0 : Fin (2 ^ 4)).val) = 0 := by decide
      rw [hz] at h
      exact h.symm
    have hc0 : qBit 0 (cnotIndex 2 0 1
        (relabelView 2 (fun q => 3 - 2 * q) u)).val = 1 := by
      have hflip := qBit_flipBit_self (N := 2) (q := 0)
        (by decide : (0 : ℕ) < 2)
        (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))
      rw [hx0] at hflip
      exact fin2_one_of_add _ hflip.symm
    have hc1 : qBit 1 (cnotIndex 2 0 1
        (relabelView 2 (fun q => 3 - 2 * q) u)).val = 0 := by
      have hpre := qBit_flipBit_of_ne (N := 2) (q := 0) (k := 1)
        (by decide : (1 : ℕ) ≠ 0)
        (cnotIndex 2 0 1 (relabelView 2 (fun q => 3 - 2 * q) u))
      rw [hx1] at hpre
      exact hpre.symm
    have hv0 : qBit 0 (relabelView 2 (fun q => 3 - 2 * q) u).val = 1 := by
      have hpre := cnot01_bit0 (relabelView 2 (fun q => 3 - 2 * q) u)
      rw [hc0] at hpre
      exact hpre.symm
    have hv1 : qBit 1 (relabelView 2 (fun q => 3 - 2 * q) u).val = 1 := by
      have hflip : qBit 1 (cnotIndex 2 0 1
          (relabelView 2 (fun q => 3 - 2 * q) u)).val =
          qBit 1 (relabelView 2 (fun q => 3 - 2 * q) u).val + 1 := by
        unfold cnotIndex
        have hc : qBit 0 (relabelView 2 (fun q => 3 - 2 * q) u).val = 1 :=
          hv0
        rw [ite_eq_left hc]
        exact qBit_flipBit_self (by decide : (1 : ℕ) < 2) _
      rw [hc1] at hflip
      exact fin2_one_of_add _ hflip.symm
    have hu3 : qBit 3 u.val = 1 := by
      have hv := qBit_relabelView 2 (fun q => 3 - 2 * q) u
        (by decide : (0 : ℕ) < 2)
      rw [hv0] at hv
      exact hv.symm
    have hu1 : qBit 1 u.val = 1 := by
      have hv := qBit_relabelView 2 (fun q => 3 - 2 * q) u
        (by decide : (1 : ℕ) < 2)
      rw [hv1] at hv
      exact hv.symm
    apply fin_eq_of_qBit_eq
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · rw [hu0]
      decide
    · rw [hu1]
      decide
    · rw [hu2]
      decide
    · rw [hu3]
      decide
  · intro hu10
    rw [hu10]
    have hv : relabelView 2 (fun q => 3 - 2 * q) (10 : Fin (2 ^ 4)) =
        (3 : Fin (2 ^ 2)) := by decide
    have hc : cnotIndex 2 0 1 (3 : Fin (2 ^ 2)) = (1 : Fin (2 ^ 2)) := by
      decide
    have hw : flipBit 2 0 (1 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) := by decide
    rw [hv, hc, hw]
    apply fin_eq_of_qBit_eq
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 0 := by
        intro q hq
        have hdisj : q = 0 ∨ q = 1 := by omega
        rcases hdisj with rfl | rfl <;> decide
      rw [qBit_relabelInsert_of_forall_ne _ _ hne]
      decide
    · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
        (by decide : (1 : ℕ) < 2)]
      decide
    · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 2 := by
        intro q hq
        have hdisj : q = 0 ∨ q = 1 := by omega
        rcases hdisj with rfl | rfl <;> decide
      rw [qBit_relabelInsert_of_forall_ne _ _ hne]
      decide
    · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
        (by decide : (0 : ℕ) < 2)]
      decide

/-- At `N = 2` with `π q = 1 - q` and `g = (0, 1, cnotLowEntries)`, the fiber
action equals the CNOT pullback at control `1` target `0`, at every `Ψ` and
`u`, with no hypotheses. -/
theorem relabelGate_swap_cnot_fiber_eq_cnotIndex
    (Ψ : Fin (2 ^ 2) → ℂ) (u : Fin (2 ^ 2)) :
    applyGate 2 (0, 1, cnotLowEntries)
      (fun s => Ψ (relabelInsert 2 (fun q => 1 - q) s u))
      (relabelView 2 (fun q => 1 - q) u) =
      Ψ (cnotIndex 2 1 0 u) := by
  have hfib := applyGate_relabelGate (n := 2) (N := 2)
    (π := fun q => 1 - q) (g := (0, 1, cnotLowEntries))
    hg1 hinj_swap2 hpi_swap2 Ψ u
  have hrel : relabelGate (fun q => 1 - q) (0, 1, cnotLowEntries) =
      controlledGate xGate 1 0 :=
    relabelGate_ctrlLow xGate _
  have hcnot := applyGate_cnot (N := 2) (c := 1) (t := 0)
    (by decide) (by decide) (by decide) Ψ u
  rw [← hfib, hrel]
  exact hcnot

#print axioms relabelGate_swap_cnot_fiber_eq_cnotIndex

/-- At `N = 4` with `π q = 3 - 2 * q` and `gsA` the CNOT-then-X list, the
relabeled circuit sends `Pi.single 0 1` to `Pi.single 8 1`, with no
hypotheses. -/
theorem relabelCircuit_interleave_gsA_eq_single8 :
    applyCircuit 4 ([(0, 1, cnotLowEntries),
      embeddedGate xGate 0 1].map (relabelGate (fun q => 3 - 2 * q)))
      (Pi.single 0 1) = Pi.single 8 1 := by
  funext u
  have hfib := applyCircuit_map_relabelGate (n := 2) (N := 4)
    (π := fun q => 3 - 2 * q)
    (gs := [(0, 1, cnotLowEntries), embeddedGate xGate 0 1])
    hgsA hinj214 hpi214 (Pi.single (M := fun _ => ℂ) 0 1) u
  have hcirc : applyCircuit 2 [(0, 1, cnotLowEntries), embeddedGate xGate 0 1]
      (fun s => (Pi.single (M := fun _ => ℂ) 0 1)
        (relabelInsert 2 (fun q => 3 - 2 * q) s u))
      (relabelView 2 (fun q => 3 - 2 * q) u) =
      (Pi.single (M := fun _ => ℂ) (0 : Fin (2 ^ 4)) 1)
        (relabelInsert 2 (fun q => 3 - 2 * q)
          (cnotIndex 2 0 1
            (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))) u) := by
    show applyGate 2 (embeddedGate xGate 0 1)
      (applyGate 2 (0, 1, cnotLowEntries) _) _ = _
    rw [g2_action, g1_action]
  rw [hfib, hcirc]
  have hiff := insert_eq_zero_iff u
  by_cases h8 : u = 8
  · rw [h8] at hiff ⊢
    have hy0 : relabelInsert 2 (fun q => 3 - 2 * q)
        (cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) 8))) 8 =
        (0 : Fin (2 ^ 4)) := hiff.mpr rfl
    rw [hy0, Pi.single_eq_same, Pi.single_eq_same]
  · have hyne : relabelInsert 2 (fun q => 3 - 2 * q)
        (cnotIndex 2 0 1
          (flipBit 2 0 (relabelView 2 (fun q => 3 - 2 * q) u))) u ≠ 0 := by
      intro hcon
      exact h8 (hiff.mp hcon)
    rw [Pi.single_eq_of_ne hyne]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin (2 ^ 4) => ℂ) h8 1).symm

#print axioms relabelCircuit_interleave_gsA_eq_single8

/-- At `N = 4` with `π q = 3 - 2 * q` and `gsA.reverse` the X-then-CNOT list,
the relabeled circuit sends `Pi.single 0 1` to `Pi.single 10 1`, with no
hypotheses. -/
theorem relabelCircuit_interleave_gsARev_eq_single10 :
    applyCircuit 4 ([(0, 1, cnotLowEntries),
      embeddedGate xGate 0 1].reverse.map (relabelGate (fun q => 3 - 2 * q)))
      (Pi.single 0 1) = Pi.single 10 1 := by
  funext u
  have hfib := applyCircuit_map_relabelGate (n := 2) (N := 4)
    (π := fun q => 3 - 2 * q)
    (gs := [(0, 1, cnotLowEntries), embeddedGate xGate 0 1].reverse)
    hgsArev hinj214 hpi214 (Pi.single (M := fun _ => ℂ) 0 1) u
  have hcirc : applyCircuit 2
      [(0, 1, cnotLowEntries), embeddedGate xGate 0 1].reverse
      (fun s => (Pi.single (M := fun _ => ℂ) 0 1)
        (relabelInsert 2 (fun q => 3 - 2 * q) s u))
      (relabelView 2 (fun q => 3 - 2 * q) u) =
      (Pi.single (M := fun _ => ℂ) (0 : Fin (2 ^ 4)) 1)
        (relabelInsert 2 (fun q => 3 - 2 * q)
          (flipBit 2 0 (cnotIndex 2 0 1
            (relabelView 2 (fun q => 3 - 2 * q) u))) u) := by
    show applyGate 2 (0, 1, cnotLowEntries)
      (applyGate 2 (embeddedGate xGate 0 1) _) _ = _
    rw [g1_action, g2_action]
  rw [hfib, hcirc]
  have hiff := insert_eq_zero_iff10 u
  by_cases h10 : u = 10
  · rw [h10] at hiff ⊢
    have hy0 : relabelInsert 2 (fun q => 3 - 2 * q)
        (flipBit 2 0 (cnotIndex 2 0 1
          (relabelView 2 (fun q => 3 - 2 * q) 10))) 10 =
        (0 : Fin (2 ^ 4)) := hiff.mpr rfl
    rw [hy0, Pi.single_eq_same, Pi.single_eq_same]
  · have hyne : relabelInsert 2 (fun q => 3 - 2 * q)
        (flipBit 2 0 (cnotIndex 2 0 1
          (relabelView 2 (fun q => 3 - 2 * q) u))) u ≠ 0 := by
      intro hcon
      exact h10 (hiff.mp hcon)
    rw [Pi.single_eq_of_ne hyne]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin (2 ^ 4) => ℂ) h10 1).symm

#print axioms relabelCircuit_interleave_gsARev_eq_single10

/-- At `N = 4` with `π q = q + 2` and `gsA` the CNOT-then-X list, the relabeled
circuit sends `tensorProd (zeroState 2) χ` to `tensorProd (zeroState 2)`
applied to the `2`-qubit circuit output, at every `χ`, with no hypotheses. -/
theorem relabelCircuit_offset_tensorProd (χ : Fin (2 ^ 2) → ℂ) :
    applyCircuit 4 ([(0, 1, cnotLowEntries), embeddedGate xGate 0 1].map
      (relabelGate (fun q => q + 2)))
      (tensorProd (zeroState 2) χ) =
      tensorProd (zeroState 2)
        (applyCircuit 2 [(0, 1, cnotLowEntries), embeddedGate xGate 0 1] χ) := by
  funext u
  have hfib := applyCircuit_map_relabelGate (n := 2) (N := 4)
    (π := fun q => q + 2)
    (gs := [(0, 1, cnotLowEntries), embeddedGate xGate 0 1])
    hgsA hinj_off hpi_off (tensorProd (zeroState 2) χ) u
  rw [hfib]
  have hfib_eq : ∀ s : Fin (2 ^ 2),
      (tensorProd (zeroState 2) χ)
        (relabelInsert 2 (fun q => q + 2) s u) =
        zeroState 2 ⟨u.val % 4, by
          have h := u.isLt
          simp at h
          omega⟩ * χ s := by
    intro s
    have hmod := insert_offset_mod4 s u
    have hdiv := insert_offset_div4 s u
    unfold tensorProd
    congr 1
    · congr 1
      apply Fin.ext
      show (relabelInsert 2 (fun q => q + 2) s u).val % 4 = u.val % 4
      exact hmod
    · congr 1
      apply Fin.ext
      show (relabelInsert 2 (fun q => q + 2) s u).val / 4 = s.val
      exact hdiv
  have hview := view_offset_eq_div4 u
  rw [hview]
  have hout : tensorProd (zeroState 2)
      (applyCircuit 2 [(0, 1, cnotLowEntries), embeddedGate xGate 0 1] χ) u =
      zeroState 2 ⟨u.val % 4, by
        have h := u.isLt
        simp at h
        omega⟩ *
        (applyCircuit 2 [(0, 1, cnotLowEntries), embeddedGate xGate 0 1] χ)
          ⟨u.val / 4, by
            have h := u.isLt
            simp at h
            omega⟩ := rfl
  rw [hout]
  by_cases h0 : u.val % 4 = 0
  · have hC1 : zeroState 2 ⟨u.val % 4, by
        have h := u.isLt
        simp at h
        omega⟩ = 1 := by
      unfold zeroState
      simp [h0]
    have hF0 : (fun s => (tensorProd (zeroState 2) χ)
        (relabelInsert 2 (fun q => q + 2) s u)) = χ := by
      funext s
      rw [hfib_eq s, hC1, one_mul]
    rw [hF0, hC1, one_mul]
  · have hC0 : zeroState 2 ⟨u.val % 4, by
        have h := u.isLt
        simp at h
        omega⟩ = 0 := by
      unfold zeroState
      simp [h0]
    have hF0 : (fun s => (tensorProd (zeroState 2) χ)
        (relabelInsert 2 (fun q => q + 2) s u)) =
        (0 : Fin (2 ^ 2) → ℂ) := by
      funext s
      rw [hfib_eq s, hC0, zero_mul]
      rfl
    rw [hF0, hC0, zero_mul]
    exact applyCircuit_gsA_zero _

#print axioms relabelCircuit_offset_tensorProd

/-- At `n = 2`, `N = 4` with `π q = 3 - 2 * q`, the view of index `10` is
index `3`, with no hypotheses. -/
theorem relabelView_interleave_10_eq_3 :
    relabelView 2 (fun q => 3 - 2 * q)
      (⟨10, by decide⟩ : Fin (2 ^ 4)) =
      (⟨3, by decide⟩ : Fin (2 ^ 2)) := by
  decide

#print axioms relabelView_interleave_10_eq_3

/-- At `n = 2`, `N = 4` with `π q = 3 - 2 * q`, inserting index `1` into index
`10` gives index `8`, with no hypotheses. -/
theorem relabelInsert_interleave_1_10_eq_8 :
    relabelInsert 2 (fun q => 3 - 2 * q)
      (⟨1, by decide⟩ : Fin (2 ^ 2)) (⟨10, by decide⟩ : Fin (2 ^ 4)) =
      (⟨8, by decide⟩ : Fin (2 ^ 4)) := by
  apply fin_eq_of_qBit_eq
  intro k hk
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 0 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    rw [qBit_relabelInsert_of_forall_ne _ _ hne]
    decide
  · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
      (by decide : (1 : ℕ) < 2)]
    decide
  · have hne : ∀ q, q < 2 → (fun q => 3 - 2 * q) q ≠ 2 := by
      intro q hq
      have hdisj : q = 0 ∨ q = 1 := by omega
      rcases hdisj with rfl | rfl <;> decide
    rw [qBit_relabelInsert_of_forall_ne _ _ hne]
    decide
  · rw [qBit_relabelInsert_self hinj214 hpi214 _ _
      (by decide : (0 : ℕ) < 2)]
    decide

#print axioms relabelInsert_interleave_1_10_eq_8

/-- At `n = 2`, `N = 4` with `π q = 3 - 2 * q`, the view of the insert of
index `1` into index `10` is index `1`, with no hypotheses. -/
theorem relabelView_insert_interleave_eq_1 :
    relabelView 2 (fun q => 3 - 2 * q)
      (relabelInsert 2 (fun q => 3 - 2 * q)
        (⟨1, by decide⟩ : Fin (2 ^ 2))
        (⟨10, by decide⟩ : Fin (2 ^ 4))) =
      (⟨1, by decide⟩ : Fin (2 ^ 2)) := by
  exact relabelView_relabelInsert hinj214 hpi214 _ _

#print axioms relabelView_insert_interleave_eq_1

/-- At `k = 2`, `n = 1`, `R = 1`, `N = 3` with `π i _ = i + 1` and `ρ _ = 0`,
the family views form a bijection, with no hypotheses. -/
theorem bijective_relabelView_family_2_1_1_3 :
    Function.Bijective fun u : Fin (2 ^ 3) =>
      ((fun i : Fin 2 => relabelView 1 (fun _ => i.val + 1) u),
        relabelView 1 (fun _ => 0) u) := by
  have hN : (3 : ℕ) = 2 * 1 + 1 := rfl
  have hcover : ∀ p, p < 3 →
      (∃ i : Fin 2, ∃ q, q < 1 ∧ (fun _ => i.val + 1) q = p) ∨
      ∃ r, r < 1 ∧ (fun _ => 0) r = p := by
    intro p hp
    have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hp3 with rfl | rfl | rfl
    · right
      exact ⟨0, by decide, rfl⟩
    · left
      exact ⟨⟨0, by decide⟩, 0, by decide, rfl⟩
    · left
      exact ⟨⟨1, by decide⟩, 0, by decide, rfl⟩
  exact bijective_relabelView_family (fun i _ => i.val + 1) (fun _ => 0)
    hcover hN

#print axioms bijective_relabelView_family_2_1_1_3

/-- At `n = 2`, `N = 2` with constant `π _ = 0` and `s = 1`, the view of the
insert differs from `s` at every `u`, with no hypotheses. -/
theorem relabelView_insert_const_ne (u : Fin (2 ^ 2)) :
    relabelView 2 (fun _ => 0)
      (relabelInsert 2 (fun _ => 0) (⟨1, by decide⟩ : Fin (2 ^ 2)) u) ≠
      (⟨1, by decide⟩ : Fin (2 ^ 2)) := by
  intro hcon
  have h0 := qBit_relabelView 2 (fun _ => 0)
    (relabelInsert 2 (fun _ => 0) (⟨1, by decide⟩ : Fin (2 ^ 2)) u)
    (by decide : (0 : ℕ) < 2)
  have h1 := qBit_relabelView 2 (fun _ => 0)
    (relabelInsert 2 (fun _ => 0) (⟨1, by decide⟩ : Fin (2 ^ 2)) u)
    (by decide : (1 : ℕ) < 2)
  rw [hcon] at h0 h1
  have hb0 : qBit 0 ((⟨1, by decide⟩ : Fin (2 ^ 2)).val) = 1 := by decide
  have hb1 : qBit 1 ((⟨1, by decide⟩ : Fin (2 ^ 2)).val) = 0 := by decide
  rw [hb0] at h0
  rw [hb1] at h1
  have hcontra : (1 : Fin 2) = 0 := h0.trans h1.symm
  exact (by decide : (1 : Fin 2) ≠ 0) hcontra

#print axioms relabelView_insert_const_ne

end CslibTest.Complexity.Classes.QuantumGates
