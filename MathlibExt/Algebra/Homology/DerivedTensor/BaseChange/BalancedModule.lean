/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.ScalarExtensionComplex
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The actual balanced coefficient tensor comparison

For a ring homomorphism f:R→S, the actual coefficient projection formula identifies
restriction of (S⊗[R]M)⊗[S]N with M⊗[R]restriction(N). Native tensor commutation and balanced
base-change cancellation construct the inverse. Pure tensors map by (s⊗m)⊗n ↦ m⊗(s•n).
No flatness hypothesis is used. Ring and coefficient universes are independent in a common
carrier world. The fixed-module and coefficient maps keep their actual tensor formulas.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.ChangeOfRings TensorProduct

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

section GenericWorld

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The balanced tensor comparison in the original restricted scalar world, built from
native tensor commutation and actual base-change cancellation. -/
def balancedModuleIso (f : R →+* S) (M : ModuleCat.{max u v w} R)
    (N : ModuleCat.{max u v w} S) :
    (restrictModules.{u, v, w} f).obj
        (ModuleCat.of S (((extendModules.{u, v, w} f).obj M) ⊗[S] N)) ≅
      ModuleCat.of R (M ⊗[R] (restrictModules.{u, v, w} f).obj N) := by
  letI : Algebra R S := f.toAlgebra
  letI : Module R N := Module.compHom N f
  letI : IsScalarTower R S N := ⟨fun r s n => mul_smul (f r) s n⟩
  exact (restrictModules.{u, v, w} f).mapIso
      (TensorProduct.comm S ((extendModules.{u, v, w} f).obj M) N).toModuleIso ≪≫
    (restrictModules.{u, v, w} f).mapIso
      (AlgebraTensorModule.cancelBaseChange R S S N M).toModuleIso ≪≫
    (TensorProduct.comm R ((restrictModules.{u, v, w} f).obj N) M).toModuleIso

/-- The comparison uses the actual balanced coefficient value on every pure tensor. -/
theorem balancedModuleIso_tmul (f : R →+* S) (M : ModuleCat.{max u v w} R)
    (N : ModuleCat.{max u v w} S) (s : S) (m : M) (n : N) :
    (balancedModuleIso.{u, v, w} f M N).hom.hom ((s ⊗ₜ[R,f] m) ⊗ₜ[S] n) =
      m ⊗ₜ[R] (s • n : (restrictModules.{u, v, w} f).obj N) := by
  rfl

end GenericWorld

section NativeTensorWorld

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The same actual balanced comparison written with native module tensor objects. -/
abbrev moduleProjectionIso (f : R →+* S) (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M ⊗ N) ≅
      M ⊗ (ModuleCat.restrictScalars f).obj N :=
  balancedModuleIso.{u, u, 0} f M N

/-- The actual comparison respects both a fixed-module map and a coefficient-module map. -/
theorem moduleProjectionIso_naturality (f : R →+* S)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') {N N' : ModuleCat.{u} S} (h : N ⟶ N') :
    (ModuleCat.restrictScalars f).map ((ModuleCat.extendScalars f).map g ⊗ₘ h) ≫
        (moduleProjectionIso f M' N').hom =
      (moduleProjectionIso f M N).hom ≫ (g ⊗ₘ (ModuleCat.restrictScalars f).map h) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (moduleProjectionIso f M' N').hom.hom
      (TensorProduct.map ((ModuleCat.extendScalars f).map g).hom h.hom z) =
    TensorProduct.map g.hom ((ModuleCat.restrictScalars f).map h).hom
      ((moduleProjectionIso f M N).hom.hom z)
  induction z using TensorProduct.inductionOn with
  | tmul x n =>
      induction x using TensorProduct.inductionOn with
      | tmul s m =>
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
            TensorProduct.map_tmul, ModuleCat.ExtendScalars.map_tmul,
            ModuleCat.restrictScalars.map_apply, balancedModuleIso_tmul, map_smul]
      | add x y hx hy =>
          simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Actual scalar extension distributes over native module tensor products, even for
nonflat scalar homomorphisms. This is the native balanced base-change equivalence. -/
def extensionTensorIso (f : R →+* S) (M N : ModuleCat.{u} R) :
    (ModuleCat.extendScalars f).obj (M ⊗ N) ≅
      (ModuleCat.extendScalars f).obj M ⊗ (ModuleCat.extendScalars f).obj N := by
  letI : Algebra R S := f.toAlgebra
  exact (AlgebraTensorModule.distribBaseChange R S M N).toModuleIso

/-- Scalar extension of the actual regular coefficient unit is the actual target unit. -/
def extensionModuleUnitIso (f : R →+* S) :
    (ModuleCat.extendScalars f).obj (𝟙_ (ModuleCat.{u} R)) ≅ 𝟙_ (ModuleCat.{u} S) := by
  letI : Algebra R S := f.toAlgebra
  exact (AlgebraTensorModule.rid R S S).toModuleIso

/-- The extension-unit inverse is the actual tensor insertion, not an arbitrary isomorphism. -/
theorem extensionModuleUnitIso_inv_apply (f : R →+* S) (s : S) :
    (extensionModuleUnitIso f).inv.hom s = s ⊗ₜ[R,f] (1 : R) := rfl

/-- Extension of a pure tensor uses the actual scalar-distribution formula. -/
theorem extensionTensorIso_tmul (f : R →+* S) (M N : ModuleCat.{u} R)
    (s : S) (m : M) (n : N) :
    (extensionTensorIso f M N).hom.hom (s ⊗ₜ[R,f] (m ⊗ₜ[R] n)) =
      (s ⊗ₜ[R,f] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,f] n) := by
  letI : Algebra R S := f.toAlgebra
  apply AlgebraTensorModule.distribBaseChange_tmul

/-- The actual scalar-distribution tensor comparison respects both original module maps. -/
theorem extensionTensorIso_naturality (f : R →+* S)
    {M M' N N' : ModuleCat.{u} R} (g : M ⟶ M') (h : N ⟶ N') :
    (ModuleCat.extendScalars f).map (g ⊗ₘ h) ≫ (extensionTensorIso f M' N').hom =
      (extensionTensorIso f M N).hom ≫
        ((ModuleCat.extendScalars f).map g ⊗ₘ (ModuleCat.extendScalars f).map h) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
      simp only [ModuleCat.ExtendScalars.map_tmul, extensionTensorIso_tmul,
        TensorProduct.map_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

end NativeTensorWorld

end ModuleCat.DerivedTensor.BaseChange
