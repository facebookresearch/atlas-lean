/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The actual left-exact integral torsion Hom functor

Native internal Hom from ZMod 2 is additive and preserves limits as the
right adjoint of tensoring. Its value on the integers is zero. Its value
on ZMod 2 is actually ZMod 2 through evaluation at one, with inverse the
native scalar-multiplication endomorphism. These are explicit values of
the original functor, without an exactness premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ModuleCat.TorsionHomLeftExact

local notation "MC" => ModuleCat.{0} ℤ

def torsion : MC := ModuleCat.of ℤ (ZMod 2)
def integers : MC := ModuleCat.of ℤ ℤ

/-- The actual native Homℤ(ZMod 2,−) functor. -/
def functor : MC ⥤ MC := ihom torsion

instance functor_additive : functor.Additive := by
  change ((linearCoyoneda ℤ MC).obj (Opposite.op torsion)).Additive
  infer_instance
instance functor_leftExact : PreservesFiniteLimits functor := by
  change PreservesFiniteLimits (ihom torsion)
  infer_instance

/-- Every original integral Hom map from ZMod 2 is zero. -/
theorem hom_to_integers_zero (f : torsion ⟶ integers) : f = 0 := by
  ext x
  have hx : x + x = (0 : ZMod 2) := by
    have h2 : (2 : ZMod 2) = 0 := by norm_num
    rw [← two_mul, h2, zero_mul]
  have h := congrArg (fun a : ZMod 2 => f a) hx
  rw [map_add, map_zero] at h
  change f x + f x = (0 : ℤ) at h
  omega

/-- The actual functor value on the original integer module is zero. -/
theorem integers_value_isZero : IsZero (functor.obj integers) := by
  letI : Subsingleton (functor.obj integers) := by
    change Subsingleton (torsion ⟶ integers)
    exact ⟨fun f g => (hom_to_integers_zero f).trans (hom_to_integers_zero g).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Evaluation at the original nonzero element one. -/
def evaluateOne : functor.obj torsion ⟶ torsion := ModuleCat.ofHom {
  toFun := fun f => f (1 : ZMod 2)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

/-- The inverse uses the native scalar-multiplication bilinear map. -/
def scalarEndomorphism : torsion ⟶ functor.obj torsion :=
  ModuleCat.ofHom (ModuleCat.homLinearEquiv.symm.toLinearMap.comp (LinearMap.mul ℤ (ZMod 2)))

theorem evaluateOne_scalar (x : torsion) : evaluateOne (scalarEndomorphism x) = x := by
  change x * (1 : ZMod 2) = x
  exact mul_one x

theorem scalar_evaluateOne (f : functor.obj torsion) : scalarEndomorphism (evaluateOne f) = f := by
  ext x
  change f (1 : ZMod 2) * x = f x
  fin_cases x <;> simp

/-- The exact native value of the original Hom functor on the original torsion module. -/
def torsion_value_iso : functor.obj torsion ≅ torsion where
  hom := evaluateOne
  inv := scalarEndomorphism
  hom_inv_id := by ext f; exact scalar_evaluateOne f
  inv_hom_id := by ext x; exact evaluateOne_scalar x

/-- The original identity map is a proved nonzero element of this actual functor value. -/
def identityElement : functor.obj torsion := 𝟙 torsion

theorem identityElement_ne_zero : identityElement ≠ 0 := by
  intro h
  have hv := congrArg (fun f : torsion ⟶ torsion => f (1 : ZMod 2)) h
  norm_num [identityElement] at hv

end ModuleCat.TorsionHomLeftExact
