/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalFiniteHomologyColimit
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Coefficient naturality of the original finite-filtration colimit reader

Every functor preserves the actual eventually-constant finite-filtration colimit.
For an exact additive coefficient functor, the original finite coefficient
coordinates identify its postcomposed diagram with the mapped bicomplex diagram.
The native colimit post-map then reads the original mapped total homology.

The same readout is natural under arbitrary noninvertible coefficient
transformations. Only the particular finite-filtration diagrams are used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

/-- Postcomposition preserves the native eventual constancy of the actual finite diagram. -/
theorem partialTotalFiniteFiltration_post_isEventuallyConstantFrom (n : ℕ) :
    (K.partialTotalFiniteFiltrationDiagram n ⋙ F).IsEventuallyConstantFrom n := by
  intro p f
  letI := (partialTotalFiniteFiltration_isEventuallyConstantFrom K n) f
  change IsIso (F.map ((K.partialTotalFiniteFiltrationDiagram n).map f))
  infer_instance

/-- The colimit of the particular postcomposed finite diagram exists for every functor. -/
instance partialTotalFiniteFiltration_post_hasColimit (n : ℕ) :
    HasColimit (K.partialTotalFiniteFiltrationDiagram n ⋙ F) :=
  (partialTotalFiniteFiltration_post_isEventuallyConstantFrom K F n).hasColimit

/-- Every functor preserves this original finite-filtration colimit without a
global colimit-preservation premise. -/
theorem preservesColimit_partialTotalFiniteFiltration (n : ℕ) :
    PreservesColimit (K.partialTotalFiniteFiltrationDiagram n) F := by
  have h := partialTotalFiniteFiltration_post_isEventuallyConstantFrom K F n
  haveI : IsIso ((F.mapCocone (K.partialTotalFiniteFiltrationCocone n)).ι.app n) := by
    letI := K.partialTotalHomologyFiltration_exhaustive_at_degree n
    change IsIso (F.map ((K.partialTotalHomologyFiltration n).ι.app ((n : ℤ) : EInt)))
    infer_instance
  exact preservesColimit_of_preserves_colimit_cocone
    (partialTotalFiniteFiltrationIsColimit K n)
    (h.isColimitOfIsIso (F.mapCocone (K.partialTotalFiniteFiltrationCocone n)))

/-- The native colimit post-map of this original finite diagram is an isomorphism. -/
theorem isIso_partialTotalFiniteFiltration_colimitPost (n : ℕ) :
    IsIso (colimit.post (K.partialTotalFiniteFiltrationDiagram n) F) := by
  letI := preservesColimit_partialTotalFiniteFiltration K F n
  change IsIso (preservesColimitIso F (K.partialTotalFiniteFiltrationDiagram n)).inv
  infer_instance

section Exact

variable [Abelian D] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The existing finite filtration coefficient coordinates form a natural Iso of
the original postcomposed and mapped-bicomplex diagrams. -/
def partialTotalFiniteFiltrationCoefficientNatIso (n : ℕ) :
    K.partialTotalFiniteFiltrationDiagram n ⋙ F ≅
      (mapBicomplex F K).partialTotalFiniteFiltrationDiagram n :=
  NatIso.ofComponents (fun p ↦ mapPartialTotalFiniteHomologyFiltrationObjIso F K n p)
    (fun {p q} (f : p ⟶ q) ↦
      mapPartialTotalFiniteHomologyFiltrationObjIso_hom_cutoff_naturality F n (leOfHom f))

/-- The native post-map and original finite coefficient coordinates have the same
actual mapped total-homology readout. -/
@[reassoc]
theorem partialTotalFiniteFiltration_colimitPost_reader (n : ℕ) :
    colimit.post (K.partialTotalFiniteFiltrationDiagram n) F ≫
        F.map (partialTotalFiniteFiltrationColimitIso K n).hom ≫
        (mapTotalHomologyIso F K n).hom =
      (HasColimit.isoOfNatIso (partialTotalFiniteFiltrationCoefficientNatIso K F n)).hom ≫
        (partialTotalFiniteFiltrationColimitIso (mapBicomplex F K) n).hom := by
  apply colimit.hom_ext
  intro p
  simp only [Category.assoc, colimit.ι_post_assoc,
    HasColimit.ι_isoOfNatIso_hom_assoc,
    partialTotalFiniteFiltrationColimitIso_ι_hom]
  change F.map (colimit.ι (K.partialTotalFiniteFiltrationDiagram n) p) ≫
      F.map (partialTotalFiniteFiltrationColimitIso K n).hom ≫
        (mapTotalHomologyIso F K n).hom =
    (mapPartialTotalFiniteHomologyFiltrationObjIso F K n p).hom ≫
      ((mapBicomplex F K).partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)
  rw [mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι,
    ← Category.assoc, ← F.map_comp, partialTotalFiniteFiltrationColimitIso_ι_hom]

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G)

local notation "β" =>
  ((α.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).app K

/-- An arbitrary exact coefficient transformation commutes with the original
finite-filtration colimit post-maps and the actual total-homology reader. -/
@[reassoc]
theorem partialTotalFiniteFiltration_colimitPost_coefficient_reader (n : ℕ) :
    colimMap (Functor.whiskerLeft (K.partialTotalFiniteFiltrationDiagram n) α) ≫
        colimit.post (K.partialTotalFiniteFiltrationDiagram n) G ≫
        G.map (partialTotalFiniteFiltrationColimitIso K n).hom ≫
        (mapTotalHomologyIso G K n).hom =
      colimit.post (K.partialTotalFiniteFiltrationDiagram n) F ≫
        F.map (partialTotalFiniteFiltrationColimitIso K n).hom ≫
        (mapTotalHomologyIso F K n).hom ≫
        HomologicalComplex.homologyMap (total.map β (ComplexShape.down ℕ)) n := by
  apply colimit.hom_ext
  intro p
  simp only [Category.assoc, ι_colimMap_assoc, Functor.whiskerLeft_app,
    colimit.ι_post_assoc]
  have hG := congrArg G.map (partialTotalFiniteFiltrationColimitIso_ι_hom K n p)
    =≫ (mapTotalHomologyIso G K n).hom
  have hF := congrArg F.map (partialTotalFiniteFiltrationColimitIso_ι_hom K n p)
    =≫ ((mapTotalHomologyIso F K n).hom ≫
      HomologicalComplex.homologyMap (total.map β (ComplexShape.down ℕ)) n)
  simp only [Functor.map_comp, Category.assoc] at hG hF
  rw [hG, hF, ← mapTotalHomologyIso_hom_coefficient_naturality F G α K]
  simpa only [Category.assoc] using
    (α.naturality ((K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt))).symm
      =≫ (mapTotalHomologyIso G K n).hom

end Exact

end HomologicalComplex₂
