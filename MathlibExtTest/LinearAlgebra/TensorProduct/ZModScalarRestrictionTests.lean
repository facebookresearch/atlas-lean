/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.CompatibleSMulNaturality
public import MathlibExt.LinearAlgebra.TensorProduct.KilledBy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero residue tensor classes and coefficient naturality

The class of `1 ⊗ 3` over the integers maps to a class detected as `3` in `ZMod 4`.
It is nonzero although multiplication by four kills it. The two coefficient maps multiply
by two and three and change both carrier universes. Both sides of the canonical naturality
square have the same nonzero coordinate `2`.

A copy of the residue ring in a higher universe gives the same integer tensor class.
The modulus-zero example retains ordinary integer multiplication.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace ZModScalarRestrictionTests

universe u v w

private instance instCompatibleIntResidue (n : ℕ) (M : Type u) (N : Type v)
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod n) M] [Module (ZMod n) N] :
    TensorProduct.CompatibleSMul ℤ (ZMod n) M N :=
  TensorProduct.CompatibleSMul.of_algebraMap_surjective M N (ZMod.intCast_surjective)

private instance instCompatibleIntLiftedResidue (n : ℕ) (M : Type u) (N : Type v)
    [AddCommGroup M] [AddCommGroup N]
    [Module (ULift.{w} (ZMod n)) M] [Module (ULift.{w} (ZMod n)) N] :
    TensorProduct.CompatibleSMul ℤ (ULift.{w} (ZMod n)) M N := by
  apply TensorProduct.CompatibleSMul.of_algebraMap_surjective
  intro a
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective a.down
  refine ⟨z, ?_⟩
  apply ULift.ext
  exact hz

private abbrev R := ZMod 4
private abbrev L := ULift.{0} R
private abbrev N := ULift.{1} R
private abbrev L' := ULift.{2} R
private abbrev N' := ULift.{3} R
private abbrev E := ULift.{4} R

private def x : L := ULift.up 1
private def y : N := ULift.up 3

private def forward : L ⊗[ℤ] N ≃ₗ[ℤ] L ⊗[R] N :=
  (TensorProduct.equivOfCompatibleSMul ℤ R ℤ L N).symm

private def detector : L ⊗[R] N →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv : L ≃ₗ[R] R).toLinearMap
      (ULift.moduleEquiv : N ≃ₗ[R] R).toLinearMap)

private theorem forward_coordinate : detector (forward (x ⊗ₜ[ℤ] y)) = 3 := by
  change detector (x ⊗ₜ[R] y) = 3
  simp [detector, x, y]

example : forward (x ⊗ₜ[ℤ] y) ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [forward_coordinate, map_zero] at h'
  exact (by decide : (3 : R) ≠ 0) h'

private theorem integer_class_ne_zero : (x ⊗ₜ[ℤ] y : L ⊗[ℤ] N) ≠ 0 := by
  intro h
  have h' := congrArg (fun z => detector (forward z)) h
  rw [forward_coordinate, map_zero, map_zero] at h'
  exact (by decide : (3 : R) ≠ 0) h'

example : (4 : ℕ) • (x ⊗ₜ[ℤ] y : L ⊗[ℤ] N) = 0 := by
  apply TensorProduct.nsmul_eq_zero_of_left 4
  intro m
  apply ULift.ext
  change (4 : ℕ) • m.down = 0
  rw [nsmul_eq_mul, Nat.cast_ofNat, show (4 : R) = 0 by decide, zero_mul]

example : forward.symm (x ⊗ₜ[R] y) = x ⊗ₜ[ℤ] y := by
  rfl

private def f : L →ₗ[R] L' :=
  (ULift.moduleEquiv : L' ≃ₗ[R] R).symm.toLinearMap.comp
    ((2 : R) • (ULift.moduleEquiv : L ≃ₗ[R] R).toLinearMap)

private def g : N →ₗ[R] N' :=
  (ULift.moduleEquiv : N' ≃ₗ[R] R).symm.toLinearMap.comp
    ((3 : R) • (ULift.moduleEquiv : N ≃ₗ[R] R).toLinearMap)

private def top : L ⊗[ℤ] N →ₗ[ℤ] L' ⊗[R] N' :=
  (TensorProduct.map f g).toAddMonoidHom.toIntLinearMap.comp forward.toLinearMap

private def bottom : L ⊗[ℤ] N →ₗ[ℤ] L' ⊗[R] N' :=
  (TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N').symm.toLinearMap.comp
    (TensorProduct.map f.toAddMonoidHom.toIntLinearMap g.toAddMonoidHom.toIntLinearMap)

private theorem naturality : top = bottom := by
  apply LinearMap.ext
  intro z
  apply (TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N').injective
  have hn := congrArg (fun k => k (forward z))
    (TensorProduct.equivOfCompatibleSMul_naturality ℤ R f g)
  have hvalue : TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ) z =
      TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N'
        (TensorProduct.map f g (forward z)) := by
    let e := TensorProduct.equivOfCompatibleSMul ℤ R ℤ L N
    have he : e (forward z) = z := e.apply_symm_apply z
    change TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)
        (e (forward z)) = TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N'
          (TensorProduct.map f g (forward z)) at hn
    exact (congrArg (fun x =>
      TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ) x) he).symm.trans hn
  change TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N'
      (TensorProduct.map f g (forward z)) =
    TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N'
      ((TensorProduct.equivOfCompatibleSMul ℤ R ℤ L' N').symm
        (TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ) z))
  rw [LinearEquiv.apply_symm_apply]
  exact hvalue.symm

private def targetDetector : L' ⊗[R] N' →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv : L' ≃ₗ[R] R).toLinearMap
      (ULift.moduleEquiv : N' ≃ₗ[R] R).toLinearMap)

private theorem top_coordinate : targetDetector (top (x ⊗ₜ[ℤ] y)) = 2 := by
  change (2 : R) * (3 * 3) = 2
  decide

example : targetDetector (bottom (x ⊗ₜ[ℤ] y)) = 2 := by
  rw [← naturality]
  exact top_coordinate

example : top (x ⊗ₜ[ℤ] y) ≠ 0 := by
  intro h
  have h' := congrArg targetDetector h
  rw [top_coordinate, map_zero] at h'
  exact (by decide : (2 : R) ≠ 0) h'

example : bottom (x ⊗ₜ[ℤ] y) ≠ 0 := by
  rw [← naturality]
  intro h
  have h' := congrArg targetDetector h
  rw [top_coordinate, map_zero] at h'
  exact (by decide : (2 : R) ≠ 0) h'

private def liftedForward : L ⊗[E] N ≃ₗ[ℤ] L ⊗[ℤ] N :=
  TensorProduct.equivOfCompatibleSMul ℤ E ℤ L N

example : liftedForward (x ⊗ₜ[E] y) = x ⊗ₜ[ℤ] y := rfl

example : (x ⊗ₜ[E] y : L ⊗[E] N) ≠ 0 := by
  intro h
  have h' := congrArg liftedForward h
  change (x ⊗ₜ[ℤ] y : L ⊗[ℤ] N) = liftedForward 0 at h'
  rw [map_zero] at h'
  exact integer_class_ne_zero h'

private instance instResidueZeroIntegerModule : Module (ZMod 0) ℤ :=
  AddCommGroup.zmodModule (n := 0) (fun z : ℤ => zero_nsmul z)

example :
    (TensorProduct.lid ℤ ℤ)
      (TensorProduct.equivOfCompatibleSMul ℤ (ZMod 0) ℤ ℤ ℤ
        ((TensorProduct.equivOfCompatibleSMul ℤ (ZMod 0) ℤ ℤ ℤ).symm
          ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)))) = 35 := by
  have h := (TensorProduct.equivOfCompatibleSMul ℤ (ZMod 0) ℤ ℤ ℤ).apply_symm_apply
    ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ))
  have hv : (TensorProduct.lid ℤ ℤ) ((5 : ℤ) ⊗ₜ[ℤ] (7 : ℤ)) = 35 := by
    change (5 : ℤ) * 7 = 35
    norm_num
  exact (congrArg (TensorProduct.lid ℤ ℤ) h).trans hv

end ZModScalarRestrictionTests
