/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalFiniteHomologyCutoffs
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Stabilization and colimit of the original finite homology-image filtration

In fixed homological degree `n`, the original filtration is exhaustive at cutoff
`n`. Its inclusions at all later finite cutoffs are therefore isomorphisms. This
gives native eventual constancy for the finite restriction of the existing
filtration diagram and identifies its colimit with original total homology.

The colimit reader is the original filtration inclusion at every finite cutoff.
The construction uses the native eventual-constant colimit theorem and is natural
in actual bicomplex morphisms. No convergence statement for spectral pages or
interchange of homology with an arbitrary colimit is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

/-- The native monotone functor of the original finite cutoff cast. -/
def partialTotalFiniteCutoffIndexFunctor : ℕ ⥤ EInt :=
  (show Monotone (fun p : ℕ ↦ ((p : ℤ) : EInt)) from by
    intro p q h
    exact_mod_cast h).functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Restrict the existing homology-filtration diagram to its original finite cutoffs. -/
abbrev partialTotalFiniteFiltrationDiagram (n : ℕ) : ℕ ⥤ C :=
  partialTotalFiniteCutoffIndexFunctor ⋙ (K.partialTotalHomologyFiltration n).diagram

/-- Above the native exhaustive cutoff, the original filtration inclusion is an Iso. -/
theorem isIso_partialTotalFiniteFiltration_ι (n p : ℕ) (h : n ≤ p) :
    IsIso ((K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)) := by
  letI := K.partialTotalHomologyFiltration_exhaustive_at_degree n
  haveI : Epi ((K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)) :=
    epi_of_epi_fac (K.partialTotalHomologyFiltration_map_comp_ι n
      (show ((n : ℤ) : EInt) ≤ ((p : ℤ) : EInt) by exact_mod_cast h))
  exact isIso_of_mono_of_epi _

/-- The image inclusion in original total homology is an Iso above degree `n`. -/
theorem isIso_partialTotalFiniteHomologyImage_ι (n p : ℕ) (h : n ≤ p) :
    IsIso (image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n)) := by
  letI := isIso_partialTotalFiniteFiltration_ι K n p h
  haveI : IsIso ((K.partialTotalHomologyFiltrationObjIsoImage n p).hom ≫
      image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n)) := by
    rw [K.partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.partialTotalHomologyFiltrationObjIsoImage n p).hom _

/-- The actual native image cutoff map stabilizes above the exhaustive cutoff. -/
theorem isIso_partialTotalFiniteHomologyImageCutoffMap
    (n : ℕ) {p q : ℕ} (hnp : n ≤ p) (hpq : p ≤ q) :
    IsIso (partialTotalFiniteHomologyImageCutoffMap K n hpq) := by
  letI := isIso_partialTotalFiniteHomologyImage_ι K n p hnp
  letI := isIso_partialTotalFiniteHomologyImage_ι K n q (hnp.trans hpq)
  haveI : IsIso (partialTotalFiniteHomologyImageCutoffMap K n hpq ≫
      image.ι (HomologicalComplex.homologyMap (K.partialTotalι q) n)) := by
    rw [partialTotalFiniteHomologyImageCutoffMap_ι]
    infer_instance
  exact IsIso.of_isIso_comp_right _ _

/-- The finite restriction is eventually constant from its native degree cutoff. -/
theorem partialTotalFiniteFiltration_isEventuallyConstantFrom (n : ℕ) :
    (K.partialTotalFiniteFiltrationDiagram n).IsEventuallyConstantFrom n := by
  intro p f
  letI := isIso_partialTotalFiniteFiltration_ι K n p (leOfHom f)
  letI := K.partialTotalHomologyFiltration_exhaustive_at_degree n
  haveI : IsIso ((K.partialTotalFiniteFiltrationDiagram n).map f ≫
      (K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)) := by
    change IsIso ((K.partialTotalHomologyFiltration n).diagram.map
      (partialTotalFiniteCutoffIndexFunctor.map f) ≫
        (K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt))
    rw [K.partialTotalHomologyFiltration_map_comp_ι]
    infer_instance
  exact IsIso.of_isIso_comp_right _ _

/-- The original finite-filtration cocone has original total homology as its point. -/
def partialTotalFiniteFiltrationCocone (n : ℕ) :
    Cocone (K.partialTotalFiniteFiltrationDiagram n) where
  pt := (K.total (ComplexShape.down ℕ)).homology n
  ι :=
    { app := fun p ↦ (K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt)
      naturality := by
        intro p q f
        change (K.partialTotalHomologyFiltration n).diagram.map
          (partialTotalFiniteCutoffIndexFunctor.map f) ≫
            (K.partialTotalHomologyFiltration n).ι.app ((q : ℤ) : EInt) =
          (K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt) ≫ 𝟙 _
        rw [Category.comp_id]
        exact K.partialTotalHomologyFiltration_map_comp_ι n
          (leOfHom (partialTotalFiniteCutoffIndexFunctor.map f)) }

/-- The original cocone is a colimit by native eventual constancy and its retained Iso leg. -/
def partialTotalFiniteFiltrationIsColimit (n : ℕ) :
    IsColimit (K.partialTotalFiniteFiltrationCocone n) := by
  letI : IsIso ((K.partialTotalFiniteFiltrationCocone n).ι.app n) :=
    K.partialTotalHomologyFiltration_exhaustive_at_degree n
  exact (partialTotalFiniteFiltration_isEventuallyConstantFrom K n).isColimitOfIsIso _

/-- The chosen native colimit exists without an ambient countable-colimit hypothesis. -/
instance partialTotalFiniteFiltration_hasColimit (n : ℕ) :
    HasColimit (K.partialTotalFiniteFiltrationDiagram n) :=
  (partialTotalFiniteFiltration_isEventuallyConstantFrom K n).hasColimit

/-- The native chosen colimit reads the original total homology through its original cocone. -/
def partialTotalFiniteFiltrationColimitIso (n : ℕ) :
    colimit (K.partialTotalFiniteFiltrationDiagram n) ≅
      (K.total (ComplexShape.down ℕ)).homology n :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit (K.partialTotalFiniteFiltrationDiagram n))
    (partialTotalFiniteFiltrationIsColimit K n)

/-- Every original finite filtration leg has its original total-homology readout. -/
@[reassoc]
theorem partialTotalFiniteFiltrationColimitIso_ι_hom (n p : ℕ) :
    colimit.ι (K.partialTotalFiniteFiltrationDiagram n) p ≫
        (partialTotalFiniteFiltrationColimitIso K n).hom =
      (K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (K.partialTotalFiniteFiltrationDiagram n))
    (partialTotalFiniteFiltrationIsColimit K n) p

variable {K} {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Restrict the existing original bicomplex-filtration transformation to finite cutoffs. -/
def partialTotalFiniteFiltrationNatTrans (φ : K ⟶ L) (n : ℕ) :
    K.partialTotalFiniteFiltrationDiagram n ⟶ L.partialTotalFiniteFiltrationDiagram n :=
  Functor.whiskerLeft partialTotalFiniteCutoffIndexFunctor
    (partialTotalHomologyFiltrationNatTrans φ n)

/-- The native colimit reader is natural in the original bicomplex map. -/
@[reassoc]
theorem partialTotalFiniteFiltrationColimitIso_hom_naturality (φ : K ⟶ L) (n : ℕ) :
    colimMap (partialTotalFiniteFiltrationNatTrans φ n) ≫
        (partialTotalFiniteFiltrationColimitIso L n).hom =
      (partialTotalFiniteFiltrationColimitIso K n).hom ≫
        HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n := by
  apply colimit.hom_ext
  intro p
  simp only [Category.assoc, ι_colimMap_assoc,
    partialTotalFiniteFiltrationColimitIso_ι_hom,
    partialTotalFiniteFiltrationColimitIso_ι_hom_assoc,
    partialTotalFiniteFiltrationNatTrans, Functor.whiskerLeft_app]
  exact partialTotalHomologyFiltrationMapComponent_ι φ n ((p : ℤ) : EInt)

end HomologicalComplex₂
