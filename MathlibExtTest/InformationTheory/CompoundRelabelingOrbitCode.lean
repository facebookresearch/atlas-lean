/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CompoundRelabelingOrbitCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open scoped BigOperators
open InformationTheory

example (H : Type*) [Group H] [Fintype H] (k : ℕ) :
    IsGreatest {M : ℕ |
      ∃ (enc : Fin M → Fin (k + 1) → H) (dec : (Fin (k + 1) → H) → Fin M),
        ∀ (g : H) (m : Fin M), dec (fun i => g * enc m i) = m}
      (Nat.card H ^ k) := by
  classical
  obtain ⟨hcode, hcount⟩ := (compound_relabeling_orbit_code H H).1 (k + 1)
  let N := Nat.card (MulAction.orbitRel.Quotient H (Fin (k + 1) → H))
  have hid : Nat.card (MulAction.fixedBy H (1 : H)) = Nat.card H := by
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  have hnone (g : H) (hg : g ≠ 1) : Nat.card (MulAction.fixedBy H g) = 0 := by
    let _ : IsEmpty (MulAction.fixedBy H g) := ⟨fun z => by
      have hz : g * z.val = z.val := MulAction.mem_fixedBy.mp z.property
      apply hg
      exact mul_right_cancel (show g * z.val = 1 * z.val by simpa using hz)⟩
    exact Nat.card_of_isEmpty
  have hsum : (∑ g : H, Nat.card (MulAction.fixedBy H g) ^ (k + 1)) =
      Nat.card H ^ (k + 1) := by
    rw [Finset.sum_eq_single (1 : H)]
    · rw [hid]
    · intro g _ hg
      rw [hnone g hg,zero_pow (Nat.succ_ne_zero _)]
    · simp
  have hmul : N * Nat.card H = Nat.card H ^ k * Nat.card H := by
    change N * Nat.card H = _ at hcount
    rw [hsum, pow_succ] at hcount
    exact hcount
  have hN : N = Nat.card H ^ k := Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  change IsGreatest _ N at hcode
  rw [hN] at hcode
  exact hcode
