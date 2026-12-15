/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexMap
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Whiskering

/-!
# Additive functors and original product totals

Countable-product preservation becomes preservation of the original
fiber coproducts in opposite categories. The existing totalization
comparison then gives a comparison of the actual product totals.
Native opposite natural isomorphisms and unop retain both original
product-projection equations and arbitrary bicomplex maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
    [TotalComplexShape (.down ℤ) (.down ℤ) (.down ℤ)]
    (F : C ⥤ D) [F.Additive]
    (hprod : ∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F)

local instance productTotalFunctor_fiber_countable (n : ℤ) :
    Countable (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n) := by
  dsimp [TotalFiber]
  infer_instance

local instance productTotalFunctor_source_coproducts (n : ℤ) :
    HasColimitsOfShape (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ := by
  infer_instance

local instance productTotalFunctor_target_coproducts (n : ℤ) :
    HasColimitsOfShape (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ := by
  infer_instance

def productTotalFunctor_fiber_preserved (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op := by
  let J := TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n
  haveI : PreservesLimitsOfShape (Discrete J) F := hprod J
  haveI : PreservesLimitsOfShape (Discrete J)ᵒᵖ F :=
    preservesLimitsOfShape_of_equiv (Discrete.opposite J).symm F
  exact preservesColimitsOfShape_op (J := Discrete J) F

/-- Native opposite/unop transports the existing total comparison as a natural isomorphism. -/
def mapProductTotalNatIso :
    letI : ∀ n : ℤ, PreservesColimitsOfShape
        (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
      fun n => productTotalFunctor_fiber_preserved F hprod n
    (mapAfterTotalFunctor (c₁ := .down ℤ) (c₂ := .down ℤ) F.op (.down ℤ)).op ⋙
        HomologicalComplex.unopFunctor D (.down ℤ) ≅
      (totalAfterMapFunctor (c₁ := .down ℤ) (c₂ := .down ℤ) F.op (.down ℤ)).op ⋙
        HomologicalComplex.unopFunctor D (.down ℤ) :=
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  Functor.isoWhiskerRight
    (NatIso.op ((mapTotalNatIso (c₁ := .down ℤ) (c₂ := .down ℤ) F.op (.down ℤ)).symm))
    (HomologicalComplex.unopFunctor D (.down ℤ))

/-- The component comparison is between mapping the original total and totalizing mapped cells. -/
def mapProductTotalIso (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) :
    (F.mapHomologicalComplex (.up ℤ)).obj ((M.total (.down ℤ)).unop) ≅
      ((mapBicomplex F.op M).total (.down ℤ)).unop :=
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  (mapProductTotalNatIso F hprod).app (Opposite.op M)

/-- The forward comparison retains each original product-total projection. -/
@[reassoc]
theorem mapProductTotalIso_hom_projection
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (p q n : ℤ)
    (hpq : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    (mapProductTotalIso F hprod M).hom.f n ≫
        ((mapBicomplex F.op M).ιTotal (.down ℤ) p q n hpq).unop =
      F.map ((M.ιTotal (.down ℤ) p q n hpq).unop) := by
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  change (mapTotalXIso F.op (.down ℤ) M n).inv.unop ≫
      ((mapBicomplex F.op M).ιTotal (.down ℤ) p q n hpq).unop = _
  simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using
    congrArg (fun f => f.unop)
      (mapped_ιTotal_comp_mapTotalXIso_inv F.op (.down ℤ) M p q n hpq)

/-- The inverse comparison retains the mapped original product-total projection. -/
@[reassoc]
theorem mapProductTotalIso_inv_projection
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (p q n : ℤ)
    (hpq : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    (mapProductTotalIso F hprod M).inv.f n ≫
        F.map ((M.ιTotal (.down ℤ) p q n hpq).unop) =
      ((mapBicomplex F.op M).ιTotal (.down ℤ) p q n hpq).unop := by
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  change (mapTotalXIso F.op (.down ℤ) M n).hom.unop ≫
      F.map ((M.ιTotal (.down ℤ) p q n hpq).unop) = _
  simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using
    congrArg (fun f => f.unop)
      (map_ιTotal_comp_mapTotalXIso_hom F.op (.down ℤ) M p q n hpq)

/-- The actual opposite bicomplex map gives the original product-total naturality square. -/
@[reassoc]
theorem mapProductTotalIso_hom_naturality
    {M N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} (f : M ⟶ N) :
    (F.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.unopFunctor C (.down ℤ)).map (total.map f (.down ℤ)).op) ≫
          (mapProductTotalIso F hprod M).hom =
      (mapProductTotalIso F hprod N).hom ≫
        (HomologicalComplex.unopFunctor D (.down ℤ)).map
          (total.map ((mapBicomplexFunctor F.op).map f) (.down ℤ)).op :=
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  (mapProductTotalNatIso F hprod).hom.naturality f.op

/-- Fixed-degree homology of the actual product-total comparison, without homology exchange. -/
def mapProductTotalHomologyIso
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj ((M.total (.down ℤ)).unop)).homology n ≅
      (((mapBicomplex F.op M).total (.down ℤ)).unop).homology n :=
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  (HomologicalComplex.homologyFunctor D (.up ℤ) n).mapIso (mapProductTotalIso F hprod M)

/-- The same natural comparison passes to actual fixed-degree homology functors. -/
def mapProductTotalHomologyNatIso (n : ℤ) :=
  letI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op :=
    fun n => productTotalFunctor_fiber_preserved F hprod n
  Functor.isoWhiskerRight (mapProductTotalNatIso F hprod)
    (HomologicalComplex.homologyFunctor D (.up ℤ) n)

end HomologicalComplex₂
