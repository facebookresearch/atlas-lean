/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFour
public import Mathlib.Algebra.Ring.ULift

/-!
# A large base ring with small square-zero extension carriers

The base ring is ULift.{2} ℤ, while the extending algebra, residue algebra
and coefficient module have carrier universe zero. The same ℤ/4 → ℤ/2
kernel and finite framing give the native additive-framing construction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat

namespace MathlibExtTest.SquareZeroIndependentBaseUniverse

open SquareZeroZModFour

abbrev LargeBase := ULift.{2} ℤ

local instance largeBaseAlgebra (n : ℕ) : Algebra LargeBase (ZMod n) :=
  ((Int.castRingHom (ZMod n)).comp
    (ULift.ringEquiv.toRingHom : LargeBase →+* ℤ)).toAlgebra

abbrev SmallS : CommAlgCat.{0} LargeBase := CommAlgCat.of LargeBase (ZMod 2)
abbrev SmallE : CommAlgCat.{0} LargeBase := CommAlgCat.of LargeBase (ZMod 4)
abbrev SmallM : ModuleCat.{0} ↥SmallS := M

def residueLarge : SmallE ⟶ SmallS := CommAlgCat.ofHom
  { toRingHom := residue.hom.toRingHom
    commutes' := by
      intro r
      change residue.hom (r.down : ZMod 4) = (r.down : ZMod 2)
      exact map_intCast _ _ }

def smallCarrierExtension : FramedSquareZeroExtension SmallS SmallM :=
  FramedSquareZeroExtension.ofAdditiveFraming residueLarge residue_surjective
    kernel_square_zero kernelFrame (by
      letI := kernelFrame.module (ZMod 2)
      intro a x
      change kernelFrame (a • x : ↥kernel) = residue.hom a * kernelFrame x
      have h : (residue.hom a • x : ↥kernel) = (a • x : ↥kernel) :=
        Subtype.ext (kernel_lift_action (residue.hom a) x a rfl)
      rw [← h]
      exact (kernelFrame.linearEquiv (ZMod 2)).map_smul (residue.hom a) x)

theorem two_nonzero : (2 : ↥smallCarrierExtension.E) ≠ 0 := by
  change (2 : ZMod 4) ≠ 0
  exact SquareZeroZModFour.two_nonzero

theorem frame_two : smallCarrierExtension.kerIso two = (1 : ZMod 2) := by
  rw [smallCarrierExtension, FramedSquareZeroExtension.ofAdditiveFraming_kerIso_apply]
  exact SquareZeroZModFour.frame_two

end MathlibExtTest.SquareZeroIndependentBaseUniverse
