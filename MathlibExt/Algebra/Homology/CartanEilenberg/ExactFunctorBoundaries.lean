/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact functors preserve the original boundary kernels

The boundary object is the kernel of the native cycle-class projection.
The native cycle and homology comparisons commute with that projection.
Their kernel comparison therefore identifies the actual boundary after an
exact functor with the image of the original boundary object. Both complex
maps and natural transformations retain the original comparison square.
-/

@[expose] public noncomputable section

universe uC vC uD vD w

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Native cycle comparisons commute with the original natural transformation. -/
@[reassoc]
theorem mapCyclesIso_hom_comp_app_cycles (T : ShortComplex C)
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] (τ : F ⟶ G) :
    (T.mapCyclesIso F).hom ≫ τ.app T.cycles =
      cyclesMap (T.mapNatTrans τ) ≫ (T.mapCyclesIso G).hom := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  apply (cancel_mono (G.map T.iCycles)).1
  simp only [Category.assoc, mapCyclesIso_hom_iCycles, cyclesMap_i]
  rw [← τ.naturality T.iCycles, ← Category.assoc, mapCyclesIso_hom_iCycles]

/-- The original boundary kernel comparison, using native preservation of kernels. -/
def mapHomologyKernelIso (T : ShortComplex C) (F : C ⥤ D)
    [F.Additive] [F.PreservesHomology] :
    kernel (T.map F).homologyπ ≅ F.obj (kernel T.homologyπ) := by
  letI := Functor.PreservesHomology.preservesKernel F T.homologyπ
  exact kernel.mapIso (f := (T.map F).homologyπ) (F.map T.homologyπ)
      (T.mapCyclesIso F) (T.mapHomologyIso F)
      (T.homologyπ_comp_mapHomologyIso_hom F) ≪≫
    (PreservesKernel.iso F T.homologyπ).symm

/-- The comparison retains the original inclusion into cycles. -/
@[reassoc]
theorem mapHomologyKernelIso_hom_ι (T : ShortComplex C) (F : C ⥤ D)
    [F.Additive] [F.PreservesHomology] :
    (T.mapHomologyKernelIso F).hom ≫ F.map (kernel.ι T.homologyπ) =
      kernel.ι (T.map F).homologyπ ≫ (T.mapCyclesIso F).hom := by
  letI := Functor.PreservesHomology.preservesKernel F T.homologyπ
  simp only [mapHomologyKernelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    PreservesKernel.iso_inv_ι, kernel.mapIso_hom, kernel.map_ι]

/-- The original boundary comparison is natural in a morphism of short complexes. -/
@[reassoc]
theorem mapHomologyKernelIso_hom_naturality {T U : ShortComplex C} (φ : T ⟶ U)
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    kernel.map (T.map F).homologyπ (U.map F).homologyπ
        (cyclesMap (F.mapShortComplex.map φ)) (homologyMap (F.mapShortComplex.map φ))
        (homologyπ_naturality (F.mapShortComplex.map φ)) ≫
      (U.mapHomologyKernelIso F).hom =
    (T.mapHomologyKernelIso F).hom ≫
      F.map (kernel.map T.homologyπ U.homologyπ (cyclesMap φ) (homologyMap φ)
        (homologyπ_naturality φ)) := by
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  apply (cancel_mono (F.map (kernel.ι U.homologyπ))).1
  simp only [Category.assoc]
  rw [mapHomologyKernelIso_hom_ι]
  rw [← Category.assoc, kernel.map_ι, Category.assoc,
    mapCyclesIso_hom_naturality φ F]
  rw [← F.map_comp, kernel.map_ι, F.map_comp]
  rw [← Category.assoc, mapHomologyKernelIso_hom_ι, Category.assoc]

/-- The original boundary comparison is natural in a functor transformation. -/
@[reassoc]
theorem mapHomologyKernelIso_hom_naturality_transformation (T : ShortComplex C)
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] (τ : F ⟶ G) :
    kernel.map (T.map F).homologyπ (T.map G).homologyπ
        (cyclesMap (T.mapNatTrans τ)) (homologyMap (T.mapNatTrans τ))
        (homologyπ_naturality (T.mapNatTrans τ)) ≫
      (T.mapHomologyKernelIso G).hom =
    (T.mapHomologyKernelIso F).hom ≫ τ.app (kernel T.homologyπ) := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  apply (cancel_mono (G.map (kernel.ι T.homologyπ))).1
  simp only [Category.assoc]
  rw [mapHomologyKernelIso_hom_ι]
  rw [← Category.assoc, kernel.map_ι, Category.assoc,
    ← mapCyclesIso_hom_comp_app_cycles T τ]
  rw [← τ.naturality (kernel.ι T.homologyπ)]
  rw [← Category.assoc, mapHomologyKernelIso_hom_ι, Category.assoc]

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}

/-- An exact functor commutes with the native boundary functor for every shape. -/
def mapBoundariesFunctorIso (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ boundariesFunctor D c i ≅
      boundariesFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc i).mapHomologyKernelIso F)
    (fun f => ShortComplex.mapHomologyKernelIso_hom_naturality
      ((shortComplexFunctor C c i).map f) F)

/-- The comparison preserves the actual inclusion into native cycles. -/
@[reassoc]
theorem mapBoundariesFunctorIso_hom_ι (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : HomologicalComplex C c) (i : ι) :
    ((mapBoundariesFunctorIso F c i).app K).hom ≫ F.map (kernel.ι (K.homologyπ i)) =
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
        ((K.sc i).mapCyclesIso F).hom :=
  ShortComplex.mapHomologyKernelIso_hom_ι (K.sc i) F

/-- The comparison square keeps the original boundary maps of a functor transformation. -/
@[reassoc]
theorem mapBoundariesFunctorIso_naturality_transformation
    (K : HomologicalComplex C c) (i : ι) (F G : C ⥤ D)
    [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology] (τ : F ⟶ G) :
    boundariesMap ((τ.mapHomologicalComplex c).app K) i ≫
        ((mapBoundariesFunctorIso G c i).app K).hom =
      ((mapBoundariesFunctorIso F c i).app K).hom ≫ τ.app (K.boundaries i) :=
  ShortComplex.mapHomologyKernelIso_hom_naturality_transformation (K.sc i) τ

end HomologicalComplex
