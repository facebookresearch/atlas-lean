/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientModels
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneCoefficientNaturality

/-!
# Canonical coefficient maps on the three Milnor endpoints

The preceding lim¹ endpoint uses the existing signed-difference cokernel
comparison. The middle endpoint uses native homology of the actual
limit-post map. The current limit endpoint uses the same limit-post map
on the homology tower. The coefficient preservation hypotheses earn all
three isomorphisms, with each forward map retaining its original formula.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex.SequentialMilnorCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

/-- The actual preceding-homology lim¹ coefficient map, followed by the
native tower homology identification. -/
def leftMap :
    Φ.obj (sequentialLimOne (sequentialHomologyTower A (n - 1))) ⟶
      sequentialLimOne (sequentialHomologyTower (A ⋙ F) (n - 1)) :=
  sequentialLimOneComparison Φ (sequentialHomologyTower A (n - 1)) ≫
    sequentialLimOneMap (homologyTowerIso Φ A (n - 1)).hom

/-- The current-homology limit coefficient map retains the original
limit-post map and the actual homology-tower isomorphism. -/
def rightMap :
    Φ.obj (limit (sequentialHomologyTower A n)) ⟶
      limit (sequentialHomologyTower (A ⋙ F) n) :=
  limit.post (sequentialHomologyTower A n) Φ ≫ lim.map (homologyTowerIso Φ A n).hom

/-- The actual lim¹ coefficient isomorphism is earned from preservation
of the original product and cokernel. -/
def leftIso :
    Φ.obj (sequentialLimOne (sequentialHomologyTower A (n - 1))) ≅
      sequentialLimOne (sequentialHomologyTower (A ⋙ F) (n - 1)) :=
  sequentialLimOneFunctorIso Φ (sequentialHomologyTower A (n - 1)) ≪≫
    (sequentialLimOneFunctor (C := D)).mapIso (homologyTowerIso Φ A (n - 1))

/-- Its forward map is exactly the original preceding-homology lim¹ map. -/
@[simp]
theorem leftIso_hom : (leftIso Φ A n).hom = leftMap Φ A n := rfl

/-- The middle endpoint isomorphism uses the actual limit component of
the earned product-difference sequence isomorphism. -/
def middleIso : Φ.obj ((limit A).homology n) ≅ (limit (A ⋙ F)).homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (limit A)).symm ≪≫
    (homologyFunctor D (.up ℤ) n).mapIso
      (ShortComplex.π₁.mapIso (sequenceIso Φ A))

/-- The middle forward map retains native homology of the actual
limit-post map. -/
@[simp]
theorem middleIso_hom : (middleIso Φ A n).hom = limitHomologyMap Φ A n := by
  change ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (limit A)).inv ≫
      homologyMap ((sequenceIso Φ A).hom.τ₁) n = limitHomologyMap Φ A n
  rw [sequenceIso_hom]
  rfl

/-- The current limit endpoint isomorphism comes from preservation of
the actual homology tower limit. -/
def rightIso :
    Φ.obj (limit (sequentialHomologyTower A n)) ≅
      limit (sequentialHomologyTower (A ⋙ F) n) :=
  preservesLimitIso Φ (sequentialHomologyTower A n) ≪≫
    lim.mapIso (homologyTowerIso Φ A n)

/-- Its forward map is the same original limit-post map. -/
@[simp]
theorem rightIso_hom : (rightIso Φ A n).hom = rightMap Φ A n := rfl

/-- Every current-homology endpoint projection is the mapped original
projection followed by its native homology comparison. -/
@[reassoc]
theorem rightMap_projection (k : ℕᵒᵖ) :
    rightMap Φ A n ≫ limit.π (sequentialHomologyTower (A ⋙ F) n) k =
      Φ.map (limit.π (sequentialHomologyTower A n) k) ≫
        ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj k)).inv := by
  rw [rightMap, Category.assoc, limMap_π, ← Category.assoc, limit.post_π,
    homologyTowerIso_hom_app]

/-- Native limit homology preserves the original stage projections
through the exact-functor homology comparison. -/
@[reassoc]
theorem limitHomologyMap_projection (k : ℕᵒᵖ) :
    limitHomologyMap Φ A n ≫ homologyMap (limit.π (A ⋙ F) k) n =
      Φ.map (homologyMap (limit.π A k) n) ≫
        ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj k)).inv := by
  simp only [limitHomologyMap, Category.assoc, ← homologyMap_comp, limit.post_π]
  exact ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
    (limit.π A k)).symm

/-- The inverse product-homology identification retains the actual
product coefficient map used by the boundary square. -/
@[reassoc]
theorem homologyProductMap_inverse :
    homologyProductMap Φ A n ≫ (sequentialProductHomologyIso (A ⋙ F) n).inv =
      Φ.map (sequentialProductHomologyIso A n).inv ≫ productHomologyMap Φ A n := by
  apply (cancel_epi (Φ.map (sequentialProductHomologyIso A n).hom)).1
  rw [← Category.assoc, product_homology_square, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id, Category.id_comp]

end HomologicalComplex.SequentialMilnorCoefficients
