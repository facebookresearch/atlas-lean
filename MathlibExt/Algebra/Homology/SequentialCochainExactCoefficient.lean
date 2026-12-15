/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimitExactCoefficient
public import MathlibExt.Algebra.Homology.SequentialCochainShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact coefficient comparisons on original cochain towers

Native degreewise evaluation transports preservation of products and
finite limits to cochain complexes. The original Roos kernel then gives
the cochain limit comparison. Native short-complex homology comparisons
give an isomorphism of the mapped homology towers and retain every
original cochain morphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Evaluation of the original degreewise coefficient functor is the original term functor. -/
def sequentialCochainCoefficientEvalIso (i : ℤ) :
    (eval C (ComplexShape.up ℤ) i) ⋙ F ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ eval D (ComplexShape.up ℤ) i :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro K L f; simp)

/-- Preservation of a shape lifts from the original terms through native evaluation. -/
theorem sequentialCochainCoefficient_preservesLimitsOfShape
    {J : Type*} [SmallCategory J] [HasLimitsOfShape J C]
    [PreservesLimitsOfShape J F] :
    PreservesLimitsOfShape J (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  preservesLimitsOfShape_of_eval _ (fun i =>
    preservesLimitsOfShape_of_natIso (sequentialCochainCoefficientEvalIso F i))

/-- Exact finite limits on the original category give the same preservation on cochains. -/
theorem sequentialCochainCoefficient_preservesFiniteLimits [PreservesFiniteLimits F] :
    PreservesFiniteLimits (F.mapHomologicalComplex (ComplexShape.up ℤ)) where
  preservesFiniteLimits J _ _ := sequentialCochainCoefficient_preservesLimitsOfShape F

section Exact
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Native short-complex homology gives the actual homology coefficient comparison. -/
def sequentialCochainExactHomologyIso (K : CochainComplex C ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
      F.obj (K.homology n) :=
  (K.sc n).mapHomologyIso F

/-- The native exact comparison commutes with every original cochain map. -/
@[reassoc]
theorem sequentialCochainExactHomologyIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
        (sequentialCochainExactHomologyIso F L n).hom =
      (sequentialCochainExactHomologyIso F K n).hom ≫ F.map (homologyMap f n) := by
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C (ComplexShape.up ℤ) n).map f) F

/-- The inverse exact comparison retains the same original cochain map. -/
@[reassoc]
theorem sequentialCochainExactHomologyIso_inv_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    F.map (homologyMap f n) ≫ (sequentialCochainExactHomologyIso F L n).inv =
      (sequentialCochainExactHomologyIso F K n).inv ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n := by
  apply (cancel_mono (sequentialCochainExactHomologyIso F L n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainExactHomologyIso_naturality, Iso.inv_hom_id_assoc]

/-- Exact coefficients identify the actual mapped homology tower with the mapped original tower. -/
def sequentialCochainExactHomologyTowerIso (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        homologyFunctor D (ComplexShape.up ℤ) n ≅
      T ⋙ homologyFunctor C (ComplexShape.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun k => sequentialCochainExactHomologyIso F (T.obj k) n)
    (fun f => sequentialCochainExactHomologyIso_naturality F (T.map f) n)

/-- Native homology data prove compatibility with the original coefficient transformation. -/
@[reassoc]
theorem sequentialCochainExactHomologyIso_coefficient
    {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (K : CochainComplex C ℤ) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) n ≫
        (sequentialCochainExactHomologyIso G K n).hom =
      (sequentialCochainExactHomologyIso F K n).hom ≫ α.app (K.homology n) := by
  change ShortComplex.homologyMap ((K.sc n).mapNatTrans α) ≫
      ((K.sc n).mapHomologyIso G).hom =
    ((K.sc n).mapHomologyIso F).hom ≫ α.app (K.sc n).homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The inverse exact homology comparison retains arbitrary original coefficient maps. -/
@[reassoc]
theorem sequentialCochainExactHomologyIso_inv_coefficient
    {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) (K : CochainComplex C ℤ) (n : ℤ) :
    α.app (K.homology n) ≫ (sequentialCochainExactHomologyIso G K n).inv =
      (sequentialCochainExactHomologyIso F K n).inv ≫
        homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) n := by
  apply (cancel_mono (sequentialCochainExactHomologyIso G K n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainExactHomologyIso_coefficient, Iso.inv_hom_id_assoc]

end Exact

section Products
variable [HasCountableProducts C] [HasCountableProducts D]
  [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesFiniteLimits F]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]

local instance mappedCochainFiniteLimits :
    PreservesFiniteLimits (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  sequentialCochainCoefficient_preservesFiniteLimits F

local instance mappedCochainProducts :
    PreservesLimitsOfShape (Discrete ℕ) (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  sequentialCochainCoefficient_preservesLimitsOfShape F

local instance mappedCochainLimit :
    HasLimit (T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  hasLimit_of_sequential_product_and_kernel _

/-- Products and finite limits earn the original cochain limit coefficient isomorphism. -/
def sequentialCochainExactLimitIso :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (limit T) ≅
      limit (T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  sequentialLimitExactCoefficientIso (F.mapHomologicalComplex (ComplexShape.up ℤ)) T

/-- The original cochain limit comparison retains every original mapped limit leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainExactLimitIso_hom_π (k : ℕ) :
    (sequentialCochainExactLimitIso F T).hom ≫
        limit.π (T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) (op k) =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (limit.π T (op k)) :=
  sequentialLimitExactCoefficientIso_hom_π _ _ _

/-- The actual limit comparison retains each term of every original limit leg. -/
theorem sequentialCochainExactLimitIso_hom_π_f (k : ℕ) (i : ℤ) :
    ((sequentialCochainExactLimitIso F T).hom ≫
        limit.π (T ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) (op k)).f i =
      F.map ((limit.π T (op k)).f i) := by
  rw [sequentialCochainExactLimitIso_hom_π]
  rfl

/-- The actual cochain limit comparison is natural in original tower morphisms. -/
@[reassoc]
theorem sequentialCochainExactLimitIso_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} [HasLimit T] [HasLimit U] (φ : T ⟶ U) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (limMap φ) ≫
        (sequentialCochainExactLimitIso F U).hom =
      (sequentialCochainExactLimitIso F T).hom ≫
        limMap (Functor.whiskerRight φ (F.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  sequentialLimitExactCoefficientIso_naturality _ φ

/-- The original cochain limit comparison is natural in the coefficient functor itself. -/
@[reassoc]
theorem sequentialCochainExactLimitIso_coefficient
    {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]
    [PreservesLimitsOfShape (Discrete ℕ) G] (α : F ⟶ G) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app (limit T) ≫
        (sequentialCochainExactLimitIso G T).hom =
      (sequentialCochainExactLimitIso F T).hom ≫
        limMap (Functor.whiskerLeft T
          (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))) := by
  letI : PreservesFiniteLimits (G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    sequentialCochainCoefficient_preservesFiniteLimits G
  letI : PreservesLimitsOfShape (Discrete ℕ) (G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    sequentialCochainCoefficient_preservesLimitsOfShape G
  letI : HasLimit (T ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    hasLimit_of_sequential_product_and_kernel _
  exact sequentialLimitExactCoefficientIso_coefficient _ _ _

end Products

end HomologicalComplex
