/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveRelationMaps
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Native coefficient functors for the original positive shuffle sequence

An actual `A`-module carries the ground action by native restriction along `k → A`.
The original relation, raw and positive quotient complexes are assembled together
as one additive functor to short complexes. Its three native projections give the
coefficient functors, and its two original maps give their natural transformations.

Smaller coefficient worlds enter through the native module lift. No category of
action certificates, quotient replacement, or exactness assumption is introduced.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v v' w

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The ground action is the original native scalar restriction of the module. -/
abbrev coefficientGroundModule (X : ModuleCat.{w} A) : Module k X :=
  Module.compHom X (algebraMap k A)

attribute [local instance] coefficientGroundModule

/-- This restricted action has the original algebra-module scalar tower. -/
def coefficientGroundTower (X : ModuleCat.{w} A) : IsScalarTower k A X where
  smul_assoc r a x := by
    change (r • a) • x = (algebraMap k A r) • (a • x)
    rw [Algebra.smul_def, mul_smul]

attribute [local instance] coefficientGroundTower

/-- Ground scalars commute with the original coefficient algebra action. -/
def coefficientGroundSmulComm (X : ModuleCat.{w} A) : SMulCommClass k A X where
  smul_comm r a x := by
    change (algebraMap k A r) • (a • x) = a • ((algebraMap k A r) • x)
    rw [← mul_smul, ← mul_smul, mul_comm]

attribute [local instance] coefficientGroundSmulComm

/-- The same original sequence with the canonical ground action of an actual module. -/
def algebraPositiveShortComplexOfModule (X : ModuleCat.{max u v w} A) :
    ShortComplex (ChainComplex (ModuleCat.{max u v w} A) ℕ) :=
  algebraPositiveShortComplex.{u, v, 0, 0, w} (k := k) (A := A) (M := X)

/-- The original short exactness proof applies to every actual coefficient module. -/
theorem algebraPositiveShortComplexOfModule_shortExact (X : ModuleCat.{max u v w} A) :
    (algebraPositiveShortComplexOfModule k A X).ShortExact :=
  algebraPositiveShortComplex_shortExact.{u, v, 0, 0, w} (k := k) (A := A) (M := X)

variable {k A}

private theorem coefficientTensorId_comp
    {X Y Z : ModuleCat.{max u v w} A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : X ⊗[k] TensorPower k n A) :
    ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n x) =
      ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (((ModuleCat.restrictScalars (algebraMap k A)).map (f ≫ g)).hom) n x := by
  have h := LinearMap.congr_fun
    (ModuleCat.Algebra.Hochschild.linearMap_comp (NonUnitalAlgHom.id k A)
      (NonUnitalAlgHom.id k A)
      (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom)
      (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n) x
  change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
      (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n
      (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n x) =
    ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
      (((ModuleCat.restrictScalars (algebraMap k A)).map (f ≫ g)).hom) n x at h
  exact h

private theorem coefficientTensorId_add {X Y : ModuleCat.{max u v w} A}
    (f g : X ⟶ Y) (n : ℕ) (x : X ⊗[k] TensorPower k n A) :
    ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (((ModuleCat.restrictScalars (algebraMap k A)).map (f + g)).hom) n x =
      ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n x +
        ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro m t
    simp only [ModuleCat.Algebra.Hochschild.linearMap, TensorProduct.map_tmul,
      Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply, TensorProduct.add_tmul]
  · intro x y hx hy
    simpa only [map_add, hx, hy] using
      (add_add_add_comm
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n x)
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n x)
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n y)
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n y))

variable (k A)

/-- The original sequence map for a native module morphism, with its identity chart. -/
def algebraPositiveShortComplexModuleMap {X Y : ModuleCat.{max u v w} A} (f : X ⟶ Y) :
    algebraPositiveShortComplexOfModule k A X ⟶ algebraPositiveShortComplexOfModule k A Y :=
  algebraPositiveShortComplexMap.{u, v, v, 0, w} (AlgHom.id k A)
      (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom)
      (fun a x => f.hom.map_smul a x) ≫
    ((algebraPositiveShortComplexOfModule k A Y).mapNatIso
      (algebraRestrictionIdNatIso A)).hom

/-- One native functor retains all three columns and both original maps. -/
def algebraPositiveShortComplexCoefficientFunctor :
    ModuleCat.{max u v w} A ⥤
      ShortComplex (ChainComplex (ModuleCat.{max u v w} A) ℕ) where
  obj X := algebraPositiveShortComplexOfModule k A X
  map f := algebraPositiveShortComplexModuleMap k A f
  map_id := by
    intro X
    apply ShortComplex.Hom.ext
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (LinearMap.id : X →ₗ[k] X) n x.val = x.val
      simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (LinearMap.id : X →ₗ[k] X) n x = x
      simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q ?_
      intro x
      change (algebraPositiveRelations k A X n).mkQ
        (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (LinearMap.id : X →ₗ[k] X) n x) = (algebraPositiveRelations k A X n).mkQ x
      simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]
  map_comp := by
    intro X Y Z f g
    apply ShortComplex.Hom.ext
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map (f ≫ g)).hom) n x.val =
        ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
          (((ModuleCat.restrictScalars (algebraMap k A)).map g).hom) n
          (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
            (((ModuleCat.restrictScalars (algebraMap k A)).map f).hom) n x.val)
      exact (coefficientTensorId_comp f g n x.val).symm
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (coefficientTensorId_comp f g n x).symm
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q ?_
      intro x
      exact (congrArg (algebraPositiveRelations k A Z n).mkQ
        (coefficientTensorId_comp f g n x)).symm

instance algebraPositiveShortComplexCoefficientFunctor_additive :
    (algebraPositiveShortComplexCoefficientFunctor k A).Additive where
  map_add := by
    intro X Y f g
    apply ShortComplex.Hom.ext
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact coefficientTensorId_add f g n x.val
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact coefficientTensorId_add f g n x
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q ?_
      intro x
      exact (congrArg (algebraPositiveRelations k A Y n).mkQ
        (coefficientTensorId_add f g n x)).trans
        ((algebraPositiveRelations k A Y n).mkQ.map_add _ _)

/-- The coefficient functor on the original relation complexes. -/
def algebraPositiveRelationCoefficientFunctor :
    ModuleCat.{max u v w} A ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ :=
  algebraPositiveShortComplexCoefficientFunctor k A ⋙ ShortComplex.π₁

/-- The coefficient functor on the original algebra-linear raw complexes. -/
def algebraRawCoefficientFunctor :
    ModuleCat.{max u v w} A ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ :=
  algebraPositiveShortComplexCoefficientFunctor k A ⋙ ShortComplex.π₂

/-- The coefficient functor on the same original algebra-linear positive quotients. -/
def algebraPositiveQuotientCoefficientFunctor :
    ModuleCat.{max u v w} A ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ :=
  algebraPositiveShortComplexCoefficientFunctor k A ⋙ ShortComplex.π₃

instance algebraPositiveRelationCoefficientFunctor_additive :
    (algebraPositiveRelationCoefficientFunctor k A).Additive := inferInstance

instance algebraRawCoefficientFunctor_additive :
    (algebraRawCoefficientFunctor k A).Additive := inferInstance

instance algebraPositiveQuotientCoefficientFunctor_additive :
    (algebraPositiveQuotientCoefficientFunctor k A).Additive := inferInstance

/-- The original relation inclusion as a native coefficient-natural transformation. -/
def algebraPositiveCoefficientInclusion :
    algebraPositiveRelationCoefficientFunctor k A ⟶ algebraRawCoefficientFunctor k A :=
  Functor.whiskerLeft (algebraPositiveShortComplexCoefficientFunctor k A) ShortComplex.π₁Toπ₂

/-- The original positive projection as a native coefficient-natural transformation. -/
def algebraPositiveCoefficientProjection :
    algebraRawCoefficientFunctor k A ⟶ algebraPositiveQuotientCoefficientFunctor k A :=
  Functor.whiskerLeft (algebraPositiveShortComplexCoefficientFunctor k A) ShortComplex.π₂Toπ₃

@[simp]
theorem algebraPositiveCoefficientInclusion_app (X : ModuleCat.{max u v w} A) :
    (algebraPositiveCoefficientInclusion k A).app X =
      algebraPositiveRelationInclusion k A X := rfl

@[simp]
theorem algebraPositiveCoefficientProjection_app (X : ModuleCat.{max u v w} A) :
    (algebraPositiveCoefficientProjection k A).app X = algebraRawPositiveProjection k A X := rfl

/-- Homology remains a native functor in the original algebra-module coefficients. -/
def algebraPositiveCoefficientHomologyFunctor (n : ℕ) :
    ModuleCat.{max u v w} A ⥤ ModuleCat.{max u v w} A :=
  algebraPositiveQuotientCoefficientFunctor k A ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} A) (ComplexShape.down ℕ) n

/-- Smaller original carriers enter only through the native module lift. -/
def liftedAlgebraPositiveShortComplexCoefficientFunctor :
    ModuleCat.{w} A ⥤ ShortComplex (ChainComplex (ModuleCat.{max u v w} A) ℕ) :=
  ModuleCat.uliftFunctor.{max u v w, w} A ⋙ algebraPositiveShortComplexCoefficientFunctor k A

/-- The original positive complex of a smaller coefficient module, using the same native lift. -/
def liftedAlgebraPositiveQuotientCoefficientFunctor :
    ModuleCat.{w} A ⥤ ChainComplex (ModuleCat.{max u v w} A) ℕ :=
  liftedAlgebraPositiveShortComplexCoefficientFunctor k A ⋙ ShortComplex.π₃

/-- The native lifted coefficient homology functor; it assumes no flatness. -/
def liftedAlgebraPositiveCoefficientHomologyFunctor (n : ℕ) :
    ModuleCat.{w} A ⥤ ModuleCat.{max u v w} A :=
  liftedAlgebraPositiveQuotientCoefficientFunctor k A ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} A) (ComplexShape.down ℕ) n

end ModuleCat.Algebra.Hochschild.Symmetric
