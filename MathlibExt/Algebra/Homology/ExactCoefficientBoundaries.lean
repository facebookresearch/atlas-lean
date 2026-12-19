/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public meta import Mathlib.Tactic.Ext

/-!
# Exact coefficient comparisons for boundaries and homology

An exact additive functor preserves the native cycle kernel, homology
quotient and boundary kernel. The comparisons retain the native inclusions
and projections and are natural in transformations of exact functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w

namespace HomologicalComplex.ExactCoefficient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}

variable (K : HomologicalComplex C c) (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

def cyclesIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

def homologyIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

@[reassoc (attr := simp)]
theorem cyclesIso_hom_iCycles (i : ι) :
    (cyclesIso K F i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- The exact comparison intertwines the native cycles-to-homology projections. -/
@[reassoc]
theorem homologyπ_homologyIso_hom (i : ι) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫ (homologyIso K F i).hom =
      (cyclesIso K F i).hom ≫ F.map (K.homologyπ i) := by
  let S := K.sc i
  let h := S.homologyData.left
  change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
    (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq h F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq h F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    ← F.map_comp, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv,
    F.map_comp]
  simp only [Category.assoc]

variable {F} {G : C ⥤ D} [G.Additive] [G.PreservesHomology]

@[reassoc]
theorem cyclesIso_natTrans (τ : F ⟶ G) (i : ι) :
    cyclesMap ((τ.mapHomologicalComplex c).app K) i ≫ (cyclesIso K G i).hom =
      (cyclesIso K F i).hom ≫ τ.app (K.cycles i) := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  apply (cancel_mono (G.map (K.iCycles i))).1
  rw [Category.assoc, cyclesIso_hom_iCycles, cyclesMap_i]
  rw [Category.assoc, ← τ.naturality, ← Category.assoc, cyclesIso_hom_iCycles]
  rfl

@[reassoc]
theorem homologyIso_natTrans (τ : F ⟶ G) (i : ι) :
    homologyMap ((τ.mapHomologicalComplex c).app K) i ≫ (homologyIso K G i).hom =
      (homologyIso K F i).hom ≫ τ.app (K.homology i) := by
  apply (cancel_epi (((F.mapHomologicalComplex c).obj K).homologyπ i)).1
  rw [← Category.assoc, ← homologyπ_naturality_assoc,
    homologyπ_homologyIso_hom, cyclesIso_natTrans_assoc]
  rw [Category.assoc, τ.naturality, ← homologyπ_homologyIso_hom_assoc]

variable (F)

/-- The exact boundary comparison is the canonical isomorphism between two kernel forks. -/
def boundariesIso (i : ι) :
    ((F.mapHomologicalComplex c).obj K).boundaries i ≅ F.obj (K.boundaries i) := by
  letI : PreservesLimit (parallelPair (K.homologyπ i) 0) F :=
    Functor.PreservesHomology.preservesKernel F _
  let h := KernelFork.mapIsLimit
    (KernelFork.ofι (kernel.ι (K.homologyπ i)) (kernel.condition _))
    (kernelIsKernel (K.homologyπ i)) F
  let α : Arrow.mk (F.map (K.homologyπ i)) ≅
      Arrow.mk (((F.mapHomologicalComplex c).obj K).homologyπ i) :=
    Arrow.isoMk (cyclesIso K F i).symm (homologyIso K F i).symm (by
      apply (cancel_mono (homologyIso K F i).hom).1
      simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [homologyπ_homologyIso_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
  exact (KernelFork.mapIsoOfIsLimit h
    (kernelIsKernel (((F.mapHomologicalComplex c).obj K).homologyπ i)) α).symm

@[reassoc (attr := simp)]
theorem boundariesIso_hom_ι (i : ι) :
    (boundariesIso K F i).hom ≫ F.map (kernel.ι (K.homologyπ i)) =
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
        (cyclesIso K F i).hom := by
  dsimp only [boundariesIso, Iso.symm_hom, KernelFork.mapIsoOfIsLimit]
  simpa only [Arrow.isoMk_inv_left, Iso.symm_inv] using
    KernelFork.mapOfIsLimit_ι _ _ _

variable {F}

@[reassoc]
theorem boundariesIso_natTrans (τ : F ⟶ G) (i : ι) :
    boundariesMap ((τ.mapHomologicalComplex c).app K) i ≫ (boundariesIso K G i).hom =
      (boundariesIso K F i).hom ≫ τ.app (K.boundaries i) := by
  letI : PreservesFiniteLimits G := Functor.preservesFiniteLimits_of_preservesHomology G
  apply (cancel_mono (G.map (kernel.ι (K.homologyπ i)))).1
  rw [Category.assoc, boundariesIso_hom_ι, boundariesMap_ι_assoc,
    cyclesIso_natTrans_assoc]
  rw [Category.assoc, ← τ.naturality, ← Category.assoc, boundariesIso_hom_ι]
  simp only [Category.assoc]

@[simp]
theorem cyclesIso_id_hom (i : ι) : (cyclesIso K (𝟭 C) i).hom = 𝟙 (K.cycles i) := by
  apply (cancel_mono (K.iCycles i)).1
  simpa only [Functor.id_map, Category.id_comp] using cyclesIso_hom_iCycles K (𝟭 C) i

@[simp]
theorem homologyIso_id_hom (i : ι) : (homologyIso K (𝟭 C) i).hom = 𝟙 (K.homology i) := by
  apply (cancel_epi (K.homologyπ i)).1
  simp only [homologyπ_homologyIso_hom, cyclesIso_id_hom, Functor.id_map,
    Category.id_comp, Category.comp_id]

@[simp]
theorem boundariesIso_id_hom (i : ι) : (boundariesIso K (𝟭 C) i).hom = 𝟙 (K.boundaries i) := by
  apply (cancel_mono (kernel.ι (K.homologyπ i))).1
  simp only [boundariesIso_hom_ι, cyclesIso_id_hom, Functor.id_map,
    Category.id_comp, Category.comp_id]

end HomologicalComplex.ExactCoefficient
