/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundBifunctor
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Along
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Square
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Native derived balanced tensor under algebra and coefficient change

Let `A → B` be a homomorphism of possibly noncommutative algebras over a
commutative ring `k`. A ground-linear right coefficient map compatible with
that homomorphism gives the existing balanced tensor square. Exact scalar
restriction and the native left-derived square produce the corresponding
map of balanced Tor values.

The map is constructed independently of any CE complex or desired
comparison. Genuine projective resolutions compute its components by the
native source-lift formula. Coefficient naturality follows from the actual
underived coefficient square; no flatness or projectivity of the fixed
right coefficient is an input.
-/

@[expose] public section
noncomputable section

universe uk uA uB w

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k]
  {A : Type uA} [Ring A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B]

variable (φ : A →ₐ[k] B)
  {M M₀ : ModuleCat.{max uk uA uB w} Aᵐᵒᵖ}
  {N N₁ : ModuleCat.{max uk uA uB w} Bᵐᵒᵖ}
  (f : M →ₗ[k] N)
  (hf : ∀ a m, f (op a • m) = op (φ a) • f m)

local instance tensor_additive (Q : ModuleCat.{max uk uA uB w} Aᵐᵒᵖ) :
    (functor k A Q : ModuleCat.{max uk uA uB w} A ⥤
      ModuleCat.{max uk uA uB w} k).Additive := additive k A Q

local instance tensorB_additive (Q : ModuleCat.{max uk uA uB w} Bᵐᵒᵖ) :
    (functor k B Q : ModuleCat.{max uk uA uB w} B ⥤
      ModuleCat.{max uk uA uB w} k).Additive := additive k B Q

local instance scalarRestriction_preservesHomology :
    (ModuleCat.restrictScalars.{max uk uA uB w} φ.toRingHom).PreservesHomology :=
  Functor.preservesHomologyOfExact _

local instance targetIdentity_preservesHomology :
    (𝟭 (ModuleCat.{max uk uA uB w} k)).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The existing scalar-changing balanced square, with identity target
postcomposition made explicit for native derivation. -/
def groundAlongSquare :
    ModuleCat.restrictScalars.{max uk uA uB w} φ.toRingHom ⋙
      (functor k A M : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k) ⟶
    (functor k B N : ModuleCat.{max uk uA uB w} B ⥤ ModuleCat.{max uk uA uB w} k) ⋙
      𝟭 (ModuleCat.{max uk uA uB w} k) :=
  Along.natTrans k φ f hf

/-- The canonical balanced Tor map along the algebra/coefficient square,
constructed from exact scalar restriction and native derivation. -/
def derivedAlongSquare (n : ℕ) :
    ModuleCat.restrictScalars.{max uk uA uB w} φ.toRingHom ⋙
      (functor k A M : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k).leftDerived n ⟶
    (functor k B N : ModuleCat.{max uk uA uB w} B ⥤ ModuleCat.{max uk uA uB w} k).leftDerived n ⋙
      𝟭 (ModuleCat.{max uk uA uB w} k) :=
  Functor.leftDerivedSquareHom
    (ModuleCat.restrictScalars.{max uk uA uB w} φ.toRingHom)
    (𝟭 (ModuleCat.{max uk uA uB w} k))
    (functor k A M : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k)
    (functor k B N : ModuleCat.{max uk uA uB w} B ⥤ ModuleCat.{max uk uA uB w} k)
    (groundAlongSquare k φ f hf) n

/-- Naturality in every left `B`-module morphism. -/
@[reassoc]
theorem derivedAlongSquare_naturality (n : ℕ)
    {X Y : ModuleCat.{max uk uA uB w} B} (g : X ⟶ Y) :
    ((functor k A M).leftDerived n).map
        ((ModuleCat.restrictScalars φ.toRingHom).map g) ≫
      (derivedAlongSquare k φ f hf n).app Y =
    (derivedAlongSquare k φ f hf n).app X ≫ ((functor k B N).leftDerived n).map g :=
  (derivedAlongSquare k φ f hf n).naturality g

/-- A genuine projective resolution of the target left module computes
the canonical square; the resolution is proof data, not a result oracle. -/
theorem derivedAlongSquare_app_resolution (n : ℕ)
    {Y : ModuleCat.{max uk uA uB w} B} (Q : ProjectiveResolution Y) :
    (derivedAlongSquare k φ f hf n).app Y =
      Functor.leftDerivedSquareHomWithResolution
        (ModuleCat.restrictScalars.{max uk uA uB w} φ.toRingHom)
        (𝟭 (ModuleCat.{max uk uA uB w} k))
        (functor k A M : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k)
        (functor k B N : ModuleCat.{max uk uA uB w} B ⥤ ModuleCat.{max uk uA uB w} k)
        (groundAlongSquare k φ f hf) n Q :=
  Functor.leftDerivedSquareHom_app _ _ _ _ _ n Q

/-- The source-lift computation of the canonical square with actual
projective resolutions at both endpoints. -/
theorem derivedAlongSquare_eq_with_source_lift (n : ℕ)
    {X : ModuleCat.{max uk uA uB w} A} {Y : ModuleCat.{max uk uA uB w} B}
    (g : X ⟶ (ModuleCat.restrictScalars φ.toRingHom).obj Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : P.complex ⟶
      ((ModuleCat.restrictScalars φ.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex)
    (ha : a ≫ Functor.mapChainAugmentation (ModuleCat.restrictScalars φ.toRingHom) Q.π =
      P.π ≫ (ChainComplex.single₀ (ModuleCat.{max uk uA uB w} A)).map g) :
    ((functor k A M).leftDerived n).map g ≫ (derivedAlongSquare k φ f hf n).app Y =
      (P.isoLeftDerivedObj (functor k A M) n).hom ≫
        HomologicalComplex.homologyMap
          (((functor k A M).mapHomologicalComplex (ComplexShape.down ℕ)).map a ≫
            (Functor.mapSquareHomologicalComplex
              (ModuleCat.restrictScalars φ.toRingHom)
              (𝟭 (ModuleCat.{max uk uA uB w} k))
              (functor k A M) (functor k B N) (groundAlongSquare k φ f hf)).app Q.complex) n ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.down ℕ) n
          (𝟭 (ModuleCat.{max uk uA uB w} k))).hom.app
            (((functor k B N).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex) ≫
        (𝟭 (ModuleCat.{max uk uA uB w} k)).map (Q.isoLeftDerivedObj (functor k B N) n).inv :=
  Functor.leftDerivedSquareHom_eq_with_source_lift _ _ _ _ _ n g P Q a ha

/-- Ground right-coefficient maps induce natural transformations on the
left-derived balanced tensor functors. -/
def groundCoefficientDerivedMap (g : M₀ ⟶ M) (n : ℕ) :
    (functor k A M₀ : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k).leftDerived n ⟶
      (functor k A M : ModuleCat.{max uk uA uB w} A ⥤ ModuleCat.{max uk uA uB w} k).leftDerived n :=
  NatTrans.leftDerived (groundCoefficientTransformation k A g) n

/-- Underived source coefficient naturality of the scalar-changing
square. The map changes the coefficient representative and keeps the
left-module element fixed. -/
theorem groundAlongSquare_source_coefficient (g : M₀ ⟶ M) :
    whiskerLeft (ModuleCat.restrictScalars φ.toRingHom)
        (groundCoefficientTransformation k A g) ≫ groundAlongSquare k φ f hf =
      groundAlongSquare k φ
        (f.comp ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom)
        (fun a m => by
          change f (g.hom (op a • m)) = op (φ a) • f (g.hom m)
          rw [g.hom.map_smul, hf]) := by
  apply NatTrans.ext
  funext Y
  let RY := (ModuleCat.restrictScalars φ.toRingHom).obj Y
  letI : Module k RY := Module.compHom RY (algebraMap k A)
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m y
  change (Along.component k φ f hf Y).hom
      ((groundCoefficientComponent k A g RY).hom (TensorProduct.Balanced.mk k A M₀ RY m y)) =
    (Along.component k φ
      (f.comp ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom)
      (fun a m => by
        change f (g.hom (op a • m)) = op (φ a) • f (g.hom m)
        rw [g.hom.map_smul, hf]) Y).hom (TensorProduct.Balanced.mk k A M₀ RY m y)
  rw [groundCoefficientComponent_mk]
  rfl

/-- Source coefficient naturality persists through native derivation. -/
theorem derivedAlongSquare_source_coefficient (g : M₀ ⟶ M) (n : ℕ) :
    whiskerLeft (ModuleCat.restrictScalars φ.toRingHom) (groundCoefficientDerivedMap k g n) ≫
        derivedAlongSquare k φ f hf n =
      derivedAlongSquare k φ
        (f.comp ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).map g).hom)
        (fun a m => by
          change f (g.hom (op a • m)) = op (φ a) • f (g.hom m)
          rw [g.hom.map_smul, hf]) n := by
  unfold derivedAlongSquare groundCoefficientDerivedMap
  rw [Functor.leftDerivedSquareHom_naturality_source_functor,
    groundAlongSquare_source_coefficient]

/-- The degree-zero square retains the native augmentations to the
underived balanced tensor square. -/
theorem derivedAlongSquare_zero_augmentation :
    derivedAlongSquare k φ f hf 0 ≫
        whiskerRight (functor k B N).fromLeftDerivedZero (𝟭 (ModuleCat.{max uk uA uB w} k)) =
      whiskerLeft (ModuleCat.restrictScalars φ.toRingHom) (functor k A M).fromLeftDerivedZero ≫
        groundAlongSquare k φ f hf :=
  Functor.leftDerivedSquareHom_zero_augmentation _ _ _ _ _

/-- Underived target coefficient naturality of the algebra-changing
square, using the actual right target action. -/
theorem groundAlongSquare_target_coefficient (g : N ⟶ N₁) :
    groundAlongSquare k φ f hf ≫ groundCoefficientTransformation k B g =
      groundAlongSquare k φ
        (((ModuleCat.restrictScalars (algebraMap k Bᵐᵒᵖ)).map g).hom.comp f)
        (fun a m => by
          change g.hom (f (op a • m)) = op (φ a) • g.hom (f m)
          rw [hf, g.hom.map_smul]) := by
  apply NatTrans.ext
  funext Y
  let RY := (ModuleCat.restrictScalars φ.toRingHom).obj Y
  letI : Module k RY := Module.compHom RY (algebraMap k A)
  letI : Module k Y := Module.compHom Y (algebraMap k B)
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m y
  change (groundCoefficientComponent k B g Y).hom
      ((Along.component k φ f hf Y).hom (TensorProduct.Balanced.mk k A M RY m y)) =
    (Along.component k φ
      (((ModuleCat.restrictScalars (algebraMap k Bᵐᵒᵖ)).map g).hom.comp f)
      (fun a m => by
        change g.hom (f (op a • m)) = op (φ a) • g.hom (f m)
        rw [hf, g.hom.map_smul]) Y).hom (TensorProduct.Balanced.mk k A M RY m y)
  change (groundCoefficientComponent k B g Y).hom
    (TensorProduct.Balanced.mk k B N Y (f m) y) = _
  rw [groundCoefficientComponent_mk]
  rfl

/-- Target coefficient naturality persists through native derivation of
the actual algebra-changing square. -/
theorem derivedAlongSquare_target_coefficient (g : N ⟶ N₁) (n : ℕ) :
    derivedAlongSquare k φ f hf n ≫ groundCoefficientDerivedMap k g n =
      derivedAlongSquare k φ
        (((ModuleCat.restrictScalars (algebraMap k Bᵐᵒᵖ)).map g).hom.comp f)
        (fun a m => by
          change g.hom (f (op a • m)) = op (φ a) • g.hom (f m)
          rw [hf, g.hom.map_smul]) n := by
  unfold derivedAlongSquare groundCoefficientDerivedMap
  rw [Functor.leftDerivedSquareHom_naturality_target_functor,
    groundAlongSquare_target_coefficient]

end ModuleCat.BalancedTensor
