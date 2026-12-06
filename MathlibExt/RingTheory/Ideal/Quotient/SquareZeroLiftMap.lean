/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLiftTranslation
import Mathlib.Tactic.Abel

/-!
# Maps of fibers of square-zero lifts

A ring map carrying one ideal into another acts on the fibers over the corresponding classes.
For square-zero ideals, translation at a lift and its image identifies the fiber map with the
additive map on correction kernels. At a different target lift the coordinates acquire the
explicit difference of the two target basepoints.
-/

@[expose] public section

namespace Ideal.Quotient

variable {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
  (f : A →+* B) (h : I ≤ J.comap f)

/-- The ring map sends a square-zero lift to a square-zero lift of the image quotient class. -/
def squareZeroLiftMap {x : A ⧸ I} (a : SquareZeroLift I x) :
    SquareZeroLift J (quotientMap J f h x) :=
  ⟨f a.val, by rw [← quotientMap_mk (H := h), a.property.1],
    by rw [← map_pow, a.property.2, map_zero]⟩

/-- The fiber map is literally the original ring map on representatives. -/
@[simp] theorem squareZeroLiftMap_val {x : A ⧸ I} (a : SquareZeroLift I x) :
    (squareZeroLiftMap f h a).val = f a.val := rfl

/-- Restrict the additive map of the ring homomorphism to the two correction kernels. -/
def squareZeroLiftDirectionMap (b : A) :
    squareZeroLiftDirections I b →+ squareZeroLiftDirections J (f b) where
  toFun t := ⟨⟨f (t.val : A), h t.val.property⟩, by
    apply (mem_squareZeroLiftDirections _).mpr
    change (2 * f b) * f (t.val : A) = 0
    exact (by
      simpa only [map_mul, map_ofNat, map_zero] using
        congrArg f ((mem_squareZeroLiftDirections t.val).mp t.property))⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_zero f
  map_add' t u := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add f (t.val : A) (u.val : A)

/-- The kernel map is literally the ring map on the underlying elements. -/
@[simp] theorem squareZeroLiftDirectionMap_val (b : A) (t : squareZeroLiftDirections I b) :
    (squareZeroLiftDirectionMap f h b t).val.val = f (t.val : A) := rfl

variable {x : A ⧸ I} (hI : I ^ 2 = ⊥) (hJ : J ^ 2 = ⊥)

/-- Translating a direction and then mapping the lift agrees with mapping the direction
and translating at the image of the source basepoint. -/
theorem squareZeroLiftMap_translation (b : SquareZeroLift I x)
    (t : squareZeroLiftDirections I b.val) :
    squareZeroLiftMap f h (squareZeroLiftTranslation hI b t) =
      squareZeroLiftTranslation hJ (squareZeroLiftMap f h b)
        (squareZeroLiftDirectionMap f h b.val t) := by
  apply Subtype.ext
  exact map_add f b.val (t.val : A)

/-- Taking the difference from the image basepoint commutes with the kernel map. -/
theorem squareZeroLiftMap_translation_symm (b a : SquareZeroLift I x) :
    (squareZeroLiftTranslation hJ (squareZeroLiftMap f h b)).symm (squareZeroLiftMap f h a) =
      squareZeroLiftDirectionMap f h b.val ((squareZeroLiftTranslation hI b).symm a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact (map_sub f a.val b.val).symm

/-- In coordinates relative to another target lift, the kernel map is followed by translation
by the difference between the image of the source basepoint and the new target basepoint. -/
theorem squareZeroLiftMap_translation_change_base (b a : SquareZeroLift I x)
    (c : SquareZeroLift J (quotientMap J f h x)) :
    ((squareZeroLiftTranslation hJ c).symm (squareZeroLiftMap f h a)).val.val =
      (squareZeroLiftDirectionMap f h b.val ((squareZeroLiftTranslation hI b).symm a)).val.val +
        (f b.val - c.val) := by
  simp only [squareZeroLiftTranslation_symm_apply_val, squareZeroLiftMap_val,
    squareZeroLiftDirectionMap_val, map_sub]
  abel

end Ideal.Quotient
