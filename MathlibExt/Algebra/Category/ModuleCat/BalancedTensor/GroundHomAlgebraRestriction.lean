/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundCoefficientHom
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Along
public import Mathlib.Algebra.Algebra.Opposite

/-!
# Ground Hom coefficients under an actual algebra map

For a ground algebra map `A → B`, ground-linear Hom out of a right
`B`-module restricts to ground-linear Hom out of its actual right
`A`-restriction. The canonical ground restriction comparison supplies
the domain map; the algebra Hom action is the same native right-action
precomposition on both sides. The target remains a ground module.

The comparison is natural in the right coefficient and in the ground
target. It applies to enveloping algebra maps induced by Lie morphisms,
without flatness of the algebra map or either coefficient module.
-/

@[expose] public section
noncomputable section

universe uk uA uB v

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (φ : A →ₐ[k] B) (N : ModuleCat.{max uk uA uB v} Bᵐᵒᵖ)
  (I : ModuleCat.{max uk uA uB v} k)

local notation "NA" => (ModuleCat.restrictScalars φ.op.toRingHom).obj N

/-- Algebra restriction preserves the actual ground Hom coefficient
module, through the existing canonical ground domain restriction map. -/
def rightCoefficientHomAlgebraRestrictionIso :
    (ModuleCat.restrictScalars φ.toRingHom).obj (rightCoefficientHom k B N I) ≅
      rightCoefficientHom k A NA I := by
  let e := (Along.groundRestrictionIso k φ.op).app N
  exact (LinearEquiv.ofLinear
    { toFun := fun f => (show N →ₗ[k] I from f).comp e.hom.hom
      map_add' _ _ := rfl
      map_smul' a f := by
        apply LinearMap.ext
        intro n
        change ((φ a) • (show rightCoefficientHom k B N I from f)) n =
          (a • ((show N →ₗ[k] I from f).comp e.hom.hom)) n
        rw [rightCoefficientHom_smul_apply, rightCoefficientHom_smul_apply]
        rfl }
    { toFun := fun f => (show NA →ₗ[k] I from f).comp e.inv.hom
      map_add' _ _ := rfl
      map_smul' a f := by
        apply LinearMap.ext
        intro n
        change (a • f) n =
          ((φ a) • ((show NA →ₗ[k] I from f).comp e.inv.hom)) n
        rw [rightCoefficientHom_smul_apply, rightCoefficientHom_smul_apply]
        rfl }
    (by intro f; apply LinearMap.ext; intro n; rfl)
    (by intro f; apply LinearMap.ext; intro n; rfl)).toModuleIso

/-- The coefficient restriction map retains the original ground
functional and coefficient element. -/
@[simp] theorem rightCoefficientHomAlgebraRestrictionIso_hom_apply
    (f : rightCoefficientHom k B N I) (n : NA) :
    (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom.hom f n = f n := rfl

/-- The inverse coefficient comparison has the same original value. -/
@[simp] theorem rightCoefficientHomAlgebraRestrictionIso_inv_apply
    (f : rightCoefficientHom k A NA I) (n : N) :
    (rightCoefficientHomAlgebraRestrictionIso k φ N I).inv.hom f n = f n := rfl

/-- Ground target maps commute with the actual algebra coefficient
restriction comparison, without an algebra action on either target. -/
@[reassoc] theorem rightCoefficientHomAlgebraRestrictionIso_naturality_target
    {I' : ModuleCat.{max uk uA uB v} k} (h : I ⟶ I') :
    (ModuleCat.restrictScalars φ.toRingHom).map (rightCoefficientHomPostcomp k B N h) ≫
        (rightCoefficientHomAlgebraRestrictionIso k φ N I').hom =
      (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom ≫
        rightCoefficientHomPostcomp k A NA h := by
  apply ModuleCat.hom_ext
  ext f n
  rfl

/-- Right coefficient precomposition commutes with the actual algebra
restriction comparison in its original contravariant order. -/
@[reassoc] theorem rightCoefficientHomAlgebraRestrictionIso_naturality_coefficient
    {N' : ModuleCat.{max uk uA uB v} Bᵐᵒᵖ} (g : N ⟶ N') :
    (ModuleCat.restrictScalars φ.toRingHom).map (rightCoefficientHomPrecomp k B g I) ≫
        (rightCoefficientHomAlgebraRestrictionIso k φ N I).hom =
      (rightCoefficientHomAlgebraRestrictionIso k φ N' I).hom ≫
        rightCoefficientHomPrecomp k A ((ModuleCat.restrictScalars φ.op.toRingHom).map g) I := by
  apply ModuleCat.hom_ext
  ext f n
  rfl

end ModuleCat.BalancedTensor
