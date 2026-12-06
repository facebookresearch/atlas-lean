/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.RingAction.MonoidSequences
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs

/-! # Examples of right shifts and evaluation of equivariant ring maps -/

namespace MonoidSequencesTest

open MonoidSequences Multiplicative

variable {M R A : Type*} [Monoid M] [CommRing R] [CommRing A]

private theorem ringOperations (m : M) (x y : M → R) :
    let s := rightShiftAction M R m
    s 0 = 0 ∧ s 1 = 1 ∧ s (x + y) = s x + s y ∧ s (x * y) = s x * s y :=
  ⟨map_zero _, map_one _, map_add _ _ _, map_mul _ _ _⟩

private theorem actionLaws (a b : M) (x : M → R) :
    let s := rightShiftAction M R
    s 1 x = x ∧ s (a * b) x = s a (s b x) := by
  dsimp only
  rw [map_one, map_mul]
  exact ⟨rfl, rfl⟩

private theorem shiftConstant (m l : M) (r : R) :
    rightShiftAction M R m (Pi.constRingHom M R r) l = r := rfl

private theorem oneSided (x : Multiplicative ℕ → R) (i : ℕ) :
    rightShiftAction _ R (ofAdd (1 : ℕ)) x (ofAdd i) = x (ofAdd (i + 1)) :=
  rightShiftAction_ofAdd R 1 x i

/-- The one-sided shift on natural-number sequences loses the value at zero. -/
private theorem oneSided_not_injective :
    ¬ Function.Injective (rightShiftAction _ ℤ (ofAdd (1 : ℕ))) := by
  intro h
  let x : Multiplicative ℕ → ℤ := fun n => if n.toAdd = 0 then 1 else 0
  have hx : rightShiftAction _ ℤ (ofAdd (1 : ℕ)) x = 0 := by
    funext n
    change (if n.toAdd + 1 = 0 then (1 : ℤ) else 0) = 0
    simp
  have he := h (hx.trans (map_zero _).symm)
  exact one_ne_zero (α := ℤ) (congrFun he (ofAdd 0))

private theorem twoSided (x : Multiplicative ℤ → R) (i : ℤ) :
    rightShiftAction _ R (ofAdd (1 : ℤ)) x (ofAdd i) = x (ofAdd (i + 1)) ∧
    rightShiftAction _ R (ofAdd (-1 : ℤ)) x (ofAdd i) = x (ofAdd (i - 1)) := by
  exact ⟨rfl, rfl⟩

private theorem natGrid (x : Multiplicative (ℕ × ℕ) → R) (i j : ℕ) :
    let east := rightShiftAction _ R (ofAdd ((1, 0) : ℕ × ℕ))
    let north := rightShiftAction _ R (ofAdd ((0, 1) : ℕ × ℕ))
    east x (ofAdd (i, j)) = x (ofAdd (i+1, j)) ∧
      north x (ofAdd (i, j)) = x (ofAdd (i, j+1)) ∧ east (north x) = north (east x) := by
  exact ⟨rfl, rfl, rfl⟩

private theorem intGrid (x : Multiplicative (ℤ × ℤ) → R) (i j : ℤ) :
    let east := rightShiftAction _ R (ofAdd ((1, 0) : ℤ × ℤ))
    let north := rightShiftAction _ R (ofAdd ((0, 1) : ℤ × ℤ))
    east x (ofAdd (i, j)) = x (ofAdd (i+1, j)) ∧
      north x (ofAdd (i, j)) = x (ofAdd (i, j+1)) ∧ east (north x) = north (east x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change x (ofAdd (i + 1, j + 0)) = _
    rw [add_zero]
  · change x (ofAdd (i + 0, j + 1)) = _
    rw [add_zero]
  · funext l
    change x (ofAdd ((l.toAdd.1 + 1) + 0, (l.toAdd.2 + 0) + 1)) =
      x (ofAdd ((l.toAdd.1 + 0) + 1, (l.toAdd.2 + 1) + 0))
    simp only [add_zero]

private theorem signedGrid (x : Multiplicative (ℤ × ℤ) → R) (i j : ℤ) :
    rightShiftAction _ R (ofAdd ((-1, 0) : ℤ × ℤ)) x (ofAdd (i, j)) = x (ofAdd (i - 1, j)) ∧
    rightShiftAction _ R (ofAdd ((0, -1) : ℤ × ℤ)) x (ofAdd (i, j)) = x (ofAdd (i, j - 1)) := by
  change x (ofAdd (i + -1, j + 0)) = _ ∧ x (ofAdd (i + 0, j + -1)) = _
  simp only [add_zero, sub_eq_add_neg, and_self]

private theorem appendedWord {α : Type*} (x : FreeMonoid α → R) (u w : List α) :
    rightShiftAction _ R (.ofList w) x (.ofList u) = x (.ofList (u ++ w)) :=
  rightShiftAction_ofList R w x u

/-- A binary-word sequence supported at the word `ab` separates the two orders of shifting. -/
private theorem binaryOrder :
    let a := rightShiftAction _ ℤ (FreeMonoid.ofList [false])
    let b := rightShiftAction _ ℤ (FreeMonoid.ofList [true])
    let x := fun w : FreeMonoid Bool => if w.toList == [false, true] then (1 : ℤ) else 0
    a (b x) 1 = 1 ∧ b (a x) 1 = 0 := ⟨rfl, rfl⟩

variable [MulSemiringAction M A]

private theorem orbitEvaluation (f : A →+* R) (a : A) (m n : M) :
    let e := liftEquiv M R A
    let g := e f
    g (m • a) n = g a (n * m) ∧ g a 1 = f a ∧ e.symm g = f := by
  dsimp only
  exact ⟨congrArg f (mul_smul n m a).symm, congrArg f (one_smul M a),
    (liftEquiv M R A).symm_apply_apply f⟩

/-- Agreement just at the identity coordinate forces equality of equivariant ring maps. -/
private theorem determinedAtOne (g h : A →ₑ+*[rightShiftAction M R] (M → R))
    (h₁ : ∀ a, g a 1 = h a 1) : g = h :=
  equivariant_ext M R A h₁

end MonoidSequencesTest
