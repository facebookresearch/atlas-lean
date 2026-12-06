/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLift
import Mathlib.Tactic.Ring

/-!
# Translation in a fiber of square-zero lifts

For a square-zero ideal `I`, fixing an actual square-zero lift `b` identifies its fiber with
the additive kernel of multiplication by `2b` on `I`. The identification sends `t` to `b + t`;
its inverse subtracts `b`. Changing the lift does not change the kernel and translates the
coordinates by the difference of the basepoints.
-/

@[expose] public section

namespace Ideal.Quotient

variable {A : Type*} [CommRing A]

/-- Square-zero representatives of a given quotient element. -/
abbrev SquareZeroLift (I : Ideal A) (x : A ⧸ I) := {a : A // mk I a = x ∧ a ^ 2 = 0}

/-- The additive kernel of multiplication by `2b` restricted to the ideal. -/
def squareZeroLiftDirections (I : Ideal A) (b : A) : AddSubgroup I :=
  ((AddMonoidHom.mulLeft (2 * b)).comp I.toAddSubgroup.subtype).ker

/-- Membership in the direction subgroup is the vanishing of the correction term. -/
@[simp] theorem mem_squareZeroLiftDirections {I : Ideal A} {b : A} (t : I) :
    t ∈ squareZeroLiftDirections I b ↔ (2 * b) * (t : A) = 0 :=
  AddMonoidHom.mem_ker

variable {I : Ideal A} (hI : I ^ 2 = ⊥)

include hI in
/-- The direction subgroup depends only on the residue class of the chosen representative. -/
theorem squareZeroLiftDirections_eq {b c : A} (hbc : mk I b = mk I c) :
    squareZeroLiftDirections I b = squareZeroLiftDirections I c := by
  have hdiff := (mk_eq_mk_iff_sub_mem b c).mp hbc
  ext t
  have ht : (b - c) * (t : A) ∈ I ^ 2 := by
    simpa only [pow_two] using Ideal.mul_mem_mul hdiff t.property
  have hz : (b - c) * (t : A) = 0 := Ideal.mem_bot.mp (hI ▸ ht)
  have he : (2 * b) * (t : A) = (2 * c) * (t : A) := by
    calc
      (2 * b) * (t : A) = (2 * c) * (t : A) + 2 * ((b - c) * (t : A)) := by ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  rw [mem_squareZeroLiftDirections, mem_squareZeroLiftDirections, he]

variable {x : A ⧸ I}

/-- Translation by an actual lift identifies the correction kernel with the fiber of lifts.
The inverse records the difference from the chosen lift. -/
def squareZeroLiftTranslation (b : SquareZeroLift I x) :
    squareZeroLiftDirections I b.val ≃ SquareZeroLift I x where
  toFun t := ⟨b.val + (t.val : A), by
    constructor
    · rw [map_add, eq_zero_iff_mem.mpr t.val.property, add_zero, b.property.1]
    · have ht := (mem_squareZeroLiftDirections t.val).mp t.property
      rw [sq_add_of_mem_of_ideal_sq_eq_bot hI _ t.val.property, b.property.2, ht, add_zero]⟩
  invFun a := by
    have ht : a.val - b.val ∈ I :=
      (mk_eq_mk_iff_sub_mem a.val b.val).mp (a.property.1.trans b.property.1.symm)
    refine ⟨⟨a.val - b.val, ht⟩, (mem_squareZeroLiftDirections _).mpr ?_⟩
    have hs := sq_add_of_mem_of_ideal_sq_eq_bot hI b.val ht
    rw [show b.val + (a.val - b.val) = a.val by abel, a.property.2, b.property.2, zero_add] at hs
    exact hs.symm
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    change b.val + (t.val : A) - b.val = (t.val : A)
    abel
  right_inv a := by
    apply Subtype.ext
    change b.val + (a.val - b.val) = a.val
    abel

/-- The forward map adds the direction to the basepoint. -/
@[simp] theorem squareZeroLiftTranslation_apply_val (b : SquareZeroLift I x)
    (t : squareZeroLiftDirections I b.val) :
    (squareZeroLiftTranslation hI b t).val = b.val + (t.val : A) := rfl

/-- The inverse map is literally the difference from the basepoint. -/
@[simp] theorem squareZeroLiftTranslation_symm_apply_val (b a : SquareZeroLift I x) :
    ((squareZeroLiftTranslation hI b).symm a).val.val = a.val - b.val := rfl

/-- Changing the basepoint from `b` to `c` subtracts the `b`-coordinate of `c` from
every `b`-coordinate; the underlying direction subgroups agree by
`squareZeroLiftDirections_eq`. -/
theorem squareZeroLiftTranslation_change_base (b c a : SquareZeroLift I x) :
    ((squareZeroLiftTranslation hI c).symm a).val.val =
      ((squareZeroLiftTranslation hI b).symm a).val.val -
        ((squareZeroLiftTranslation hI b).symm c).val.val := by
  simp only [squareZeroLiftTranslation_symm_apply_val]
  abel

end Ideal.Quotient
