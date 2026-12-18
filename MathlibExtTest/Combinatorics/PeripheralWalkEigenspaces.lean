/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PeripheralWalkEigenspaces
import Mathlib.Tactic

/-! # A loop component, a parallel-edge component, and an odd cycle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.5, Problem 2.9(1)–(3), pp. 43–44. These examples are chosen
here to check the exact multiplicities, including the effect of a loop, and to test a separate
odd-cycle obstruction without loops. -/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.PeripheralWalk

private abbrev X := Option Bool
private def mixed : RotationMap X Bool where
  rot p := (p.1.map (!·), !p.2)
  rot_rot := by rintro ⟨_ | b, k⟩ <;> simp

private def tag : Component mixed → Bool := Quot.lift Option.isSome (by
  rintro a b ⟨k, rfl⟩; cases a <;> rfl)

private def representatives : Bool → X
  | false => none
  | true => some false

private lemma pair_eq : component mixed (some false) = component mixed (some true) :=
  Quot.sound (r := fun u v ↦ ∃ k, (mixed.rot (u, k)).1 = v) ⟨false, rfl⟩

private def classify : Component mixed ≃ Bool where
  toFun := tag
  invFun b := component mixed (representatives b)
  left_inv c := Quot.inductionOn c fun x ↦ by cases x with
    | none => rfl
    | some b => cases b <;> first | rfl | exact pair_eq
  right_inv b := by cases b <;> rfl

private lemma good (c : Component mixed) : Bicolorable mixed c ↔ tag c = true := by
  induction c using Quot.inductionOn with
  | _ x =>
    change Bicolorable mixed (component mixed x) ↔ x.isSome = true
    cases x with
    | none =>
      constructor
      · rintro ⟨color, h⟩; have no := h none false rfl
        change color none = !(color none) at no; cases color none <;> simp_all
      · simp
    | some b =>
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun x ↦ x.getD false, ?_⟩⟩
      intro u k hu; cases u with
      | none => have bad := congrArg tag hu; exact Bool.noConfusion bad
      | some a => rfl

private def singleGood : {c // Bicolorable mixed c} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨component mixed (some false), (good _).mpr rfl⟩
  left_inv c := Subtype.ext (classify.injective ((good _).mp c.property).symm)
  right_inv _ := rfl

example : Module.finrank ℝ ((walk mixed).eigenspace 1) = 2 ∧
    Module.finrank ℝ ((walk mixed).eigenspace (-1)) = 1 := by
  obtain ⟨p, m⟩ := multiplicities mixed
  rw [p, m, Nat.card_congr classify, Nat.card_congr singleGood]; simp [Nat.card_eq_fintype_card]

private def triangle : RotationMap (Fin 3) Bool where
  rot p := if p.2 then (finRotate 3 p.1, false) else ((finRotate 3).symm p.1, true)
  rot_rot := by rintro ⟨i, b⟩; cases b <;> simp

example : ¬(walk triangle).HasEigenvalue (-1) := by
  rw [Module.End.hasEigenvalue_iff, not_not]; apply eq_bot_iff.mpr; intro f hf
  have h := (peripheral_iff triangle (-1) (by norm_num) f).mp hf
  have h0 := h 0 true; have h1 := h 1 true; have h2 := h 2 true
  change f 1 = -1 * f 0 at h0; change f 2 = -1 * f 1 at h1; change f 0 = -1 * f 2 at h2
  change f = 0; funext i; fin_cases i
  · change f 0 = 0; linarith
  · change f 1 = 0; linarith
  · change f 2 = 0; linarith
