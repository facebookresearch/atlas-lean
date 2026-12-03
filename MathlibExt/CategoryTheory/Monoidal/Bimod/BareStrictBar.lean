/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarModules
public import MathlibExt.CategoryTheory.Monoidal.Bimod.TensorFunctor
public import MathlibExt.CategoryTheory.Functor.OriginalPointwiseTensor
public import MathlibExt.CategoryTheory.Monad.BarFunctorial
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The actual bare two-sided bar in original bimodules

The original free-right monad, first bimodule right action and last
bimodule left action construct every face and degeneracy. Both outer
algebra actions are retained on the actual bare carrier. Simplex reversal
keeps the original public endpoint order and every Fin.rev position.
No bar factory, cofibrancy, flatness or augmentation outcome is supplied.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
universe u v
namespace Bimod.BareStrictBar
open CategoryTheory Limits MonoidalCategory Opposite MonObj
open scoped Simplicial
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B D : Mon C)

/-- Every last-factor morphism enters the existing full monadic bar functor. -/
def functorValued : Bimod B D ⥤ SimplicialObject (Bimod A B ⥤ Bimod A D) :=
  Functor.OriginalPointwiseTensor.constantPair
    (BareBarModules.rightModuleFunctor A B D) (BareBarModules.leftModule A B) ⋙
      Monad.twoSidedBarFunctor (BareBarModules.monad A B)

/-- The actual simplex involution gives the original public order of both endpoint actions. -/
def reversedFunctorValued : Bimod B D ⥤ SimplicialObject (Bimod A B ⥤ Bimod A D) :=
  functorValued A B D ⋙
    (Functor.whiskeringLeft SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ
      (Bimod A B ⥤ Bimod A D)).obj SimplexCategory.rev.op

/-- Both module arguments and every original index vary in the same curried bar. -/
def curried : Bimod B D ⥤ Bimod A B ⥤ SimplicialObject (Bimod A D) :=
  reversedFunctorValued A B D ⋙
    CategoryTheory.flipFunctor SimplexCategoryᵒᵖ (Bimod A B) (Bimod A D)

/-- The complete actual structured two-sided bar is functorial in both original bimodules. -/
def barFunctor : Bimod A B × Bimod B D ⥤ SimplicialObject (Bimod A D) :=
  CategoryTheory.Prod.swap (Bimod A B) (Bimod B D) ⋙ Functor.uncurry.obj (curried A B D)

/-- Every original bar term is constructed with its two original outer actions. -/
def bar (N : Bimod A B) (M : Bimod B D) : SimplicialObject (Bimod A D) :=
  (barFunctor A B D).obj (N, M)

/-- The whole actual degree-n object is the original tensor word, with no extra quotient factor. -/
theorem bar_obj (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (bar A B D N M).obj (op ⦋n⦌) =
      OuterTensor.object A D
        ((Monad.monadPow (BareBarModules.monad A B) n).obj (toLeftModule N))
        (toRightModule M) := rfl

/-- Degree zero is literally the complete original bare tensor carrier. -/
theorem bar_zero_X (N : Bimod A B) (M : Bimod B D) :
    ((bar A B D N M).obj (op ⦋0⦌)).X = N.X ⊗ M.X := rfl

/-- Every original simplex operator is the existing actual monadic operator in reversed order. -/
theorem bar_map (N : Bimod A B) (M : Bimod B D)
    {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    (bar A B D N M).map f =
      ((Monad.twoSidedBar (BareBarModules.monad A B)
        (BareBarModules.rightModule A B D M) (BareBarModules.leftModule A B)).map
          (SimplexCategory.rev.op.map f)).app N := rfl

/-- Every original face retains its literal right/left action or multiplication and full index. -/
theorem bar_face (N : Bimod A B) (M : Bimod B D) {n : ℕ} (i : Fin (n + 2)) :
    (bar A B D N M).δ i =
      Monad.barFaceApp
        (T := BareBarModules.monad A B) (R := BareBarModules.rightModule A B D M)
        (L := BareBarModules.leftModule A B) n i.rev N := by
  rw [SimplicialObject.δ_def, bar_map]
  change ((Monad.twoSidedBar _ _ _).map
    (SimplexCategory.rev.map (SimplexCategory.δ i)).op).app N = _
  rw [SimplexCategory.rev_map_δ, Monad.twoSidedBar_map_δ_op]
  rfl

/-- Every original unit insertion retains all original positions, including degree zero. -/
theorem bar_degeneracy (N : Bimod A B) (M : Bimod B D) {n : ℕ} (i : Fin (n + 1)) :
    (bar A B D N M).σ i =
      (BareBarModules.targetFunctor A B D M).map
        (Monad.barEtaAtPos (BareBarModules.monad A B) n i.rev (toLeftModule N)) := by
  rw [SimplicialObject.σ_def, bar_map]
  change ((Monad.twoSidedBar _ _ _).map
    (SimplexCategory.rev.map (SimplexCategory.σ i)).op).app N = _
  rw [SimplexCategory.rev_map_σ, Monad.twoSidedBar_map_σ_op]
  rfl

/-- The original first bimodule action is the canonical left monadic action. -/
theorem leftModule_action_hom (N : Bimod A B) :
    ((BareBarModules.leftModule A B).action.app N).hom = N.actRight := by
  change ((rightFreeForgetAdjunction A B).counit.app N).hom = _
  rw [rightFreeForgetAdjunction_counit, rightFreeCounit_hom]

/-- The first degree-one face is the literal original first-factor right action. -/
theorem bar_face_zero_hom (N : Bimod A B) (M : Bimod B D) :
    ((bar A B D N M).δ (0 : Fin 2)).hom = N.actRight ▷ M.X := by
  rw [bar_face]
  change ((BareBarModules.targetFunctor A B D M).map
    ((BareBarModules.leftModule A B).action.app N)).hom = _
  rw [BareBarModules.targetFunctor_map_hom, leftModule_action_hom]
  rfl

/-- The last degree-one face retains the original associator and last-factor left action. -/
theorem bar_face_one_hom (N : Bimod A B) (M : Bimod B D) :
    ((bar A B D N M).δ (1 : Fin 2)).hom =
      (α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft := by
  rw [bar_face]
  change ((BareBarModules.action A B D M).app (toLeftModule N)).hom = _
  exact BareBarModules.action_hom A B D M (toLeftModule N)

section Augmentation
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The original quotient map is a morphism for both original outer actions. -/
def projection (N : Bimod A B) (M : Bimod B D) :
    OuterTensor.object A D (toLeftModule N) (toRightModule M) ⟶ tensorBimod N M where
  hom := tensorProjection N M
  left_act_hom := by
    change ((α_ A.X N.X M.X).inv ≫ (N.actLeft ▷ M.X)) ≫ tensorProjection N M =
      A.X ◁ tensorProjection N M ≫ TensorBimod.actLeft N M
    simpa only [tensorProjection, tensorBimod, Category.assoc] using
      (TensorBimod.whiskerLeft_π_actLeft N M).symm
  right_act_hom := by
    change ((α_ N.X M.X D.X).hom ≫ N.X ◁ M.actRight) ≫ tensorProjection N M =
      tensorProjection N M ▷ D.X ≫ TensorBimod.actRight N M
    simpa only [tensorProjection, tensorBimod, Category.assoc] using
      (TensorBimod.π_tensor_id_actRight N M).symm

/-- The complete original scalar projection is retained before augmentation. -/
theorem projection_hom (N : Bimod A B) (M : Bimod B D) :
    (projection A B D N M).hom = tensorProjection N M := rfl

/-- The original degree-zero projection is a whole natural pairing of actual structured modules. -/
def pairing (M : Bimod B D) :
    Monad.barObj (BareBarModules.monad A B) (BareBarModules.rightModule A B D M)
      (BareBarModules.leftModule A B) 0 ⟶ tensorRightFunctor M where
  app N := projection A B D N M
  naturality N N' f := by
    apply Bimod.hom_ext
    change (f.hom ⊗ₘ (𝟙 M.X)) ≫ tensorProjection N' M =
      tensorProjection N M ≫ (whiskerRight f M).hom
    rw [tensorHom_id]
    exact (tensorProjection_whiskerRight f M).symm

/-- The original coequalizer relation earns the whole balanced-pairing condition. -/
theorem pairing_balanced (M : Bimod B D) (N : Bimod A B) :
    (BareBarModules.rightModule A B D M).action.app (toLeftModule N) ≫
        (pairing A B D M).app N =
      (BareBarModules.targetFunctor A B D M).map
          ((BareBarModules.leftModule A B).action.app N) ≫ (pairing A B D M).app N := by
  apply Bimod.hom_ext
  change ((α_ N.X B.X M.X).hom ≫ (𝟙 N.X ⊗ₘ M.actLeft)) ≫ tensorProjection N M =
    (((BareBarModules.leftModule A B).action.app N).hom ⊗ₘ (𝟙 M.X)) ≫
      tensorProjection N M
  rw [leftModule_action_hom]
  change ((α_ N.X B.X M.X).hom ≫ (𝟙 N.X ⊗ₘ M.actLeft)) ≫ tensorProjection N M =
    (N.actRight ⊗ₘ (𝟙 M.X)) ≫ tensorProjection N M
  simp only [id_tensorHom, tensorHom_id]
  exact (coequalizer.condition (N.actRight ▷ M.X)
    ((α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft)).symm

/-- The actual balanced pairing constructs the complete augmentation over the original tensor. -/
def balancedPairing (M : Bimod B D) :=
  Monad.BalancedPairing.mkOfActionEq (pairing A B D M) (pairing_balanced A B D M)

/-- Reversal preserves every actual augmentation component and its original target. -/
def reversedAugmented (M : Bimod B D) :
    SimplicialObject.Augmented (Bimod A B ⥤ Bimod A D) where
  left := SimplexCategory.rev.op ⋙ (balancedPairing A B D M).toSimplicialAugmented.left
  right := (balancedPairing A B D M).toSimplicialAugmented.right
  hom :=
    { app := fun q =>
        (balancedPairing A B D M).toSimplicialAugmented.hom.app
          (SimplexCategory.rev.op.obj q)
      naturality := fun _ _ f =>
        (balancedPairing A B D M).toSimplicialAugmented.hom.naturality
          (SimplexCategory.rev.op.map f) }

/-- Evaluate the actual full augmented bar at the original first bimodule. -/
def augmented (N : Bimod A B) (M : Bimod B D) :
    SimplicialObject.Augmented (Bimod A D) :=
  (SimplicialObject.Augmented.whiskeringObj (Bimod A B ⥤ Bimod A D) (Bimod A D)
    ((evaluation (Bimod A B) (Bimod A D)).obj N)).obj (reversedAugmented A B D M)

/-- The evaluated augmentation retains the original actual structured bar. -/
theorem augmented_left (N : Bimod A B) (M : Bimod B D) :
    (augmented A B D N M).left = bar A B D N M := rfl

/-- Its point is the original relative tensor of the same two bimodules. -/
theorem augmented_right (N : Bimod A B) (M : Bimod B D) :
    (augmented A B D N M).right = tensorBimod N M := rfl

/-- The complete zero-degree augmentation is the literal original quotient morphism. -/
theorem augmented_zero (N : Bimod A B) (M : Bimod B D) :
    (augmented A B D N M).hom.app (op ⦋0⦌) = projection A B D N M := by
  change ((balancedPairing A B D M).toSimplicialAugmented.hom.app (op ⦋0⦌)).app N ≫ 𝟙 _ = _
  rw [Category.comp_id, Monad.BalancedPairing.toSimplicialAugmented_hom_app_mk,
    Monad.BalancedPairing.toDataHom_app_zero]
  rfl

end Augmentation
end Bimod.BareStrictBar
