/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Products
public import MathlibExt.CategoryTheory.Monad.IdempotentMonadFixedPoints
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Infinitesimal shape of affine real presheaves

On the opposite of the category of commutative real algebras, a presheaf can be evaluated on
an affine locus after reducing its coordinate algebra modulo nilpotents. Precomposition by
this reduction is a left-exact idempotent monad. The representable of the real dual numbers
becomes the represented point, with inverse given by the dual-number augmentation. A presheaf
is called coreduced here when its unit into infinitesimal shape is an isomorphism.

For the distinction between reduction `Red` and the infinitesimal path ∞-groupoid `Π_inf`, see
D. Schreiber, *Differential cohomology in a cohesive infinity-topos*, arXiv:1310.7930v1,
Definition 3.10.1. Here infinitesimal shape is defined by precomposition on affine presheaves.
-/

noncomputable section

@[expose] public section

open CategoryTheory Limits Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- The broad category of affine real loci: the opposite of all small commutative real algebras. -/
abbrev Locus := (CommAlgCat.{0} ℝ)ᵒᵖ

/-- Presheaves on affine real loci, with a value universe independent of the stage algebras. -/
abbrev Presheaf := Locusᵒᵖ ⥤ Type w

/-- Reduction of affine loci, given by the opposite of nilradical quotient of real algebras. -/
abbrev locusReduction : Locus ⥤ Locus := (CommAlgCat.reductionFunctor ℝ).op

/-- Infinitesimal shape precomposes a presheaf with reduction of the test loci. -/
def infinitesimalShape : Presheaf.{w} ⥤ Presheaf.{w} :=
  (Functor.whiskeringLeft _ _ _).obj locusReduction.op

instance : PreservesFiniteLimits infinitesimalShape.{w} := by
  unfold infinitesimalShape
  infer_instance

/-- The shape unit restricts a generalized element along the inclusion of the reduced locus. -/
def shapeUnit : 𝟭 Presheaf.{w} ⟶ infinitesimalShape.{w} where
  app X :=
    { app := fun U ↦ X.map ((CommAlgCat.reductionUnit ℝ).app U.unop.unop).op.op
      naturality := fun _ _ f ↦ by
        let η := NatTrans.op (NatTrans.op (CommAlgCat.reductionUnit.{0, 0} ℝ))
        exact (Functor.whiskerRight η X).naturality f }
  naturality X Y f := by
    apply NatTrans.ext
    funext U
    exact (f.naturality ((CommAlgCat.reductionUnit ℝ).app U.unop.unop).op.op).symm

/-- On a generalized element, the unit acts by the nilradical quotient map of its test algebra. -/
theorem shapeUnit_app_apply (X : Presheaf.{w}) (U : Locusᵒᵖ) (x : X.obj U) :
    ((shapeUnit.app X).app U) x =
      X.map (((CommAlgCat.reductionUnit ℝ).app U.unop.unop).op).op x := rfl

/-- Applying shape to a unit agrees with the unit on the shaped presheaf. -/
theorem shape_map_unit (X : Presheaf.{w}) :
    infinitesimalShape.map (shapeUnit.app X) = shapeUnit.app (infinitesimalShape.obj X) := by
  apply NatTrans.ext
  funext U
  change X.map (((CommAlgCat.reductionUnit ℝ).app
      ((CommAlgCat.reductionFunctor ℝ).obj U.unop.unop)).op).op =
    X.map (((CommAlgCat.reductionFunctor ℝ).map
      ((CommAlgCat.reductionUnit ℝ).app U.unop.unop)).op).op
  rw [CommAlgCat.reductionFunctor_map_unit]

instance (X : Presheaf.{w}) : IsIso (shapeUnit.app (infinitesimalShape.obj X)) := by
  have (U : Locusᵒᵖ) : IsIso ((shapeUnit.app (infinitesimalShape.obj X)).app U) := by
    change IsIso (X.map (((CommAlgCat.reductionFunctor ℝ).map
      ((CommAlgCat.reductionUnit ℝ).app U.unop.unop)).op).op)
    rw [CommAlgCat.reductionFunctor_map_unit]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The inverse of the unit on shaped presheaves identifies applying shape twice with applying it
once. -/
def shapeIdempotence :
    infinitesimalShape.{w} ⋙ infinitesimalShape.{w} ≅ infinitesimalShape.{w} := by
  let η₂ := Functor.whiskerLeft infinitesimalShape.{w} shapeUnit.{w}
  haveI (X : Presheaf.{w}) : IsIso (η₂.app X) :=
    inferInstanceAs (IsIso (shapeUnit.app (infinitesimalShape.obj X)))
  haveI : IsIso η₂ := NatIso.isIso_of_isIso_app _
  exact (asIso η₂).symm

/-- The inverse of shape multiplication is the unit on the shaped presheaf. -/
@[simp] theorem shapeIdempotence_inv_app (X : Presheaf.{w}) :
    shapeIdempotence.inv.app X = shapeUnit.app (infinitesimalShape.obj X) := rfl

/-- Precomposition by affine reduction, with its quotient unit, as an idempotent monad. -/
def shapeMonad : Monad Presheaf.{w} where
  toFunctor := infinitesimalShape
  η := shapeUnit
  μ := shapeIdempotence.hom
  left_unit X := by
    change shapeUnit.app (infinitesimalShape.obj X) ≫ shapeIdempotence.hom.app X =
      𝟙 (infinitesimalShape.obj X)
    exact Iso.inv_hom_id_app shapeIdempotence X
  right_unit X := by
    change infinitesimalShape.map (shapeUnit.app X) ≫ shapeIdempotence.hom.app X =
      𝟙 (infinitesimalShape.obj X)
    rw [shape_map_unit]
    exact Iso.inv_hom_id_app shapeIdempotence X
  assoc X := by
    change infinitesimalShape.map (shapeIdempotence.hom.app X) ≫ shapeIdempotence.hom.app X =
      shapeIdempotence.hom.app (infinitesimalShape.obj X) ≫ shapeIdempotence.hom.app X
    apply congrArg (· ≫ shapeIdempotence.hom.app X)
    apply (cancel_epi (shapeIdempotence.inv.app (infinitesimalShape.obj X))).mp
    calc
      _ = infinitesimalShape.map (shapeIdempotence.inv.app X ≫ shapeIdempotence.hom.app X) := by
        rw [Functor.map_comp]
        exact congrArg (· ≫ infinitesimalShape.map (shapeIdempotence.hom.app X))
          (shape_map_unit (infinitesimalShape.obj X)).symm
      _ = 𝟙 _ := by
        rw [Iso.inv_hom_id_app]
        exact infinitesimalShape.map_id _
      _ = _ := (Iso.inv_hom_id_app _ _).symm

instance : IsIso shapeMonad.{w}.μ := inferInstanceAs (IsIso shapeIdempotence.{w}.hom)

/-- The full subcategory of coreduced affine presheaves, namely those whose shape unit is an
isomorphism. -/
abbrev CoreducedPresheaf := shapeMonad.{w}.FixedPoints

/-- Infinitesimal shape with its fixed-point witness, as a functor into coreduced presheaves. -/
def shapeReflector : Presheaf.{w} ⥤ CoreducedPresheaf.{w} :=
  ObjectProperty.lift _ infinitesimalShape (fun X ↦
    inferInstanceAs (IsIso (shapeUnit.app (infinitesimalShape.obj X))))

/-- The isomorphism `Y.obj ≅ infinitesimalShape.obj Y.obj` given by `asIso` of the shape unit,
using the fixed-point witness of the coreduced presheaf `Y`. At each test locus, its forward
map restricts along the inclusion of the reduced locus. -/
def fixedUnitIso (Y : CoreducedPresheaf.{w}) : Y.obj ≅ infinitesimalShape.obj Y.obj :=
  @asIso Presheaf.{w} _ _ _ (shapeMonad.η.app Y.obj) Y.property

/-- Shape is left adjoint to inclusion of the presheaves fixed by its unit. -/
def shapeAdjunction : shapeReflector.{w} ⊣ shapeMonad.{w}.fixedPointInclusion where
  unit := shapeUnit
  counit :=
    { app := fun Y ↦ ObjectProperty.homMk (fixedUnitIso Y).inv
      naturality := fun Y Z f ↦ by
        apply ObjectProperty.hom_ext
        change infinitesimalShape.map f.hom ≫ (fixedUnitIso Z).inv =
          (fixedUnitIso Y).inv ≫ f.hom
        apply (cancel_epi (fixedUnitIso Y).hom).mp
        change shapeUnit.app Y.obj ≫ (infinitesimalShape.map f.hom ≫ (fixedUnitIso Z).inv) =
          (fixedUnitIso Y).hom ≫ (fixedUnitIso Y).inv ≫ f.hom
        rw [← Category.assoc, ← shapeUnit.naturality f.hom, Category.assoc]
        change f.hom ≫ ((fixedUnitIso Z).hom ≫ (fixedUnitIso Z).inv) = _
        rw [(fixedUnitIso Z).hom_inv_id]
        exact (Category.comp_id f.hom).trans ((fixedUnitIso Y).hom_inv_id_assoc f.hom).symm }
  left_triangle_components X := by
    apply ObjectProperty.hom_ext
    change infinitesimalShape.map (shapeUnit.app X) ≫
      (fixedUnitIso (shapeReflector.obj X)).inv = 𝟙 (infinitesimalShape.obj X)
    rw [shape_map_unit]
    exact (fixedUnitIso (shapeReflector.obj X)).hom_inv_id
  right_triangle_components Y := (fixedUnitIso Y).hom_inv_id

/-- The comparison from shape of a pullback to the pullback of the shaped arrows. -/
def shapePullbackIso {X Y Z : Presheaf.{w}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    infinitesimalShape.obj (pullback f g) ≅
      pullback (infinitesimalShape.map f) (infinitesimalShape.map g) :=
  PreservesPullback.iso infinitesimalShape f g

/-- The presheaf represented by the real algebra of dual numbers. -/
abbrev dualNumberDisk : Presheaf.{w} :=
  uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ (DualNumber ℝ)))

/-- The presheaf represented by the real base algebra. -/
abbrev point : Presheaf.{w} := uliftYoneda.{w}.obj (op (CommAlgCat.of ℝ ℝ))

/-- The represented real point is terminal: to each test algebra there is a unique algebra map
from the base ring. -/
def pointIsTerminal : IsTerminal point.{w} := by
  apply Functor.isTerminal
  intro U
  refine (Types.isTerminalEquivUnique (point.{w}.obj U)).symm ?_
  refine { default := ULift.up (CommAlgCat.ofHom (Algebra.ofId ℝ U.unop.unop)).op
           uniq := fun x ↦ ?_ }
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact Subsingleton.elim _ _

/-- The zero of the represented disk is induced by the augmentation of the dual numbers. -/
def diskZero : point.{w} ⟶ dualNumberDisk.{w} :=
  uliftYoneda.{w}.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ)).op

/-- After shape, every generalized point of the disk is determined by the augmentation into the
reduced test algebra. -/
theorem shapedDisk_subsingleton (U : Locusᵒᵖ) :
    Subsingleton ((infinitesimalShape.obj dualNumberDisk.{w}).obj U) := by
  constructor
  intro x y
  let : IsReduced (locusReduction.op.obj U).unop.unop :=
    CommAlgCat.isReduced_reduction U.unop.unop
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact (DualNumber.algHom_eq_comp_fstHom x.down.unop.hom).trans
    (DualNumber.algHom_eq_comp_fstHom y.down.unop.hom).symm

/-- Shape contracts the represented dual-number disk to the represented terminal point. The
inverse is the augmentation point followed by the shape unit of the disk. -/
def diskContraction : infinitesimalShape.obj dualNumberDisk.{w} ≅ point.{w} where
  hom := pointIsTerminal.from _
  inv := diskZero ≫ shapeUnit.app dualNumberDisk
  hom_inv_id := by
    ext U x
    exact (shapedDisk_subsingleton U).elim _ _
  inv_hom_id := pointIsTerminal.hom_ext _ _

/-- The inverse of contraction is the image of the augmentation point under the shape unit. -/
@[simp] theorem diskContraction_inv :
    diskContraction.{w}.inv = diskZero ≫ shapeUnit.app dualNumberDisk := rfl

end SyntheticDifferentialGeometry.Affine
