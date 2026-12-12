/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationFiltration

/-!
# Smart truncation on homotopy categories and additive coefficient images

The canonical smart truncation functors descend to the native homotopy
category through the actual ambient homotopies constructed in the preceding
module. The complete integer-cut filtration descends in the same way.

Homotopy equivalences are transported by their supplied inverse maps and
homotopy witnesses, not by a hypothesis asserting an output isomorphism.
An arbitrary additive coefficient functor preserves the resulting homotopies
after the truncation is formed. No commutation of that coefficient functor
with cycles, cokernels or truncation is asserted.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v uD vD

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryWithHomology C]

local notation "c" => ComplexShape.up ℤ

/-- The canonical upper smart truncation as an endofunctor on the native
homotopy category of arbitrary integer-indexed cochain complexes. -/
def smartTruncLEHomotopyFunctor (cut : ℤ) :
    HomotopyCategory C c ⥤ HomotopyCategory C c :=
  CategoryTheory.Quotient.lift _
    ((ComplexShape.embeddingUpIntLE cut).truncLEFunctor C ⋙
      HomotopyCategory.quotient C c) (by
      rintro K L f g ⟨h⟩
      exact HomotopyCategory.eq_of_homotopy _ _ (h.smartTruncLE cut))

/-- The lower smart truncation as an endofunctor on the native homotopy category. -/
def smartTruncGEHomotopyFunctor (cut : ℤ) :
    HomotopyCategory C c ⥤ HomotopyCategory C c :=
  CategoryTheory.Quotient.lift _
    ((ComplexShape.embeddingUpIntGE cut).truncGEFunctor C ⋙
      HomotopyCategory.quotient C c) (by
      rintro K L f g ⟨h⟩
      exact HomotopyCategory.eq_of_homotopy _ _ (h.smartTruncGE cut))

/-- The upper homotopy functor is induced by the existing native truncation functor. -/
def smartTruncLEHomotopyFunctorFactors (cut : ℤ) :
    HomotopyCategory.quotient C c ⋙ smartTruncLEHomotopyFunctor C cut ≅
      (ComplexShape.embeddingUpIntLE cut).truncLEFunctor C ⋙
        HomotopyCategory.quotient C c :=
  Iso.refl _

/-- The lower homotopy functor is induced by the existing native truncation functor. -/
def smartTruncGEHomotopyFunctorFactors (cut : ℤ) :
    HomotopyCategory.quotient C c ⋙ smartTruncGEHomotopyFunctor C cut ≅
      (ComplexShape.embeddingUpIntGE cut).truncGEFunctor C ⋙
        HomotopyCategory.quotient C c :=
  Iso.refl _

/-- The complete smart upper-truncation filtration as a functor out of the
native homotopy category. Every integer-cut transition is retained. -/
def smartTruncLEFiltrationHomotopyFunctor :
    HomotopyCategory C c ⥤ (ℤ ⥤ HomotopyCategory C c) :=
  CategoryTheory.Quotient.lift _
    (smartTruncLEFiltrationFunctor (C := C) ⋙
      (CategoryTheory.Functor.whiskeringRight ℤ (CochainComplex C ℤ)
        (HomotopyCategory C c)).obj (HomotopyCategory.quotient C c)) (by
      rintro K L f g ⟨h⟩
      exact smartTruncLEFiltrationMap_quotient_eq h)

/-- On every concrete complex, the descended filtration has the actual native
upper truncations as its objects in the homotopy category. -/
theorem smartTruncLEFiltrationHomotopyFunctor_obj
    (K : CochainComplex C ℤ) (cut : ℤ) :
    ((smartTruncLEFiltrationHomotopyFunctor C).obj
      ((HomotopyCategory.quotient C c).obj K)).obj cut =
        (HomotopyCategory.quotient C c).obj (K.truncLE cut) := rfl

end CochainComplex

namespace HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryWithHomology C]
  {K L : CochainComplex C ℤ}

/-- An actual cochain homotopy equivalence induces an upper-truncation
homotopy equivalence using its original inverse map and witnesses. -/
def smartTruncLE (e : _root_.HomotopyEquiv K L) (cut : ℤ) :
    _root_.HomotopyEquiv (K.truncLE cut) (L.truncLE cut) where
  hom := CochainComplex.truncLEMap e.hom cut
  inv := CochainComplex.truncLEMap e.inv cut
  homotopyHomInvId :=
    (Homotopy.ofEq
      (HomologicalComplex.truncLEMap_comp e.hom e.inv
        (ComplexShape.embeddingUpIntLE cut)).symm).trans
      ((e.homotopyHomInvId.smartTruncLE cut).trans
        (Homotopy.ofEq (HomologicalComplex.truncLEMap_id K
          (ComplexShape.embeddingUpIntLE cut))))
  homotopyInvHomId :=
    (Homotopy.ofEq
      (HomologicalComplex.truncLEMap_comp e.inv e.hom
        (ComplexShape.embeddingUpIntLE cut)).symm).trans
      ((e.homotopyInvHomId.smartTruncLE cut).trans
        (Homotopy.ofEq (HomologicalComplex.truncLEMap_id L
          (ComplexShape.embeddingUpIntLE cut))))

/-- The lower-truncation homotopy equivalence induced by an actual ambient one. -/
def smartTruncGE (e : _root_.HomotopyEquiv K L) (cut : ℤ) :
    _root_.HomotopyEquiv (K.truncGE cut) (L.truncGE cut) where
  hom := CochainComplex.truncGEMap e.hom cut
  inv := CochainComplex.truncGEMap e.inv cut
  homotopyHomInvId :=
    (Homotopy.ofEq
      (HomologicalComplex.truncGEMap_comp e.hom e.inv
        (ComplexShape.embeddingUpIntGE cut)).symm).trans
      ((e.homotopyHomInvId.smartTruncGE cut).trans
        (Homotopy.ofEq (HomologicalComplex.truncGEMap_id K
          (ComplexShape.embeddingUpIntGE cut))))
  homotopyInvHomId :=
    (Homotopy.ofEq
      (HomologicalComplex.truncGEMap_comp e.inv e.hom
        (ComplexShape.embeddingUpIntGE cut)).symm).trans
      ((e.homotopyInvHomId.smartTruncGE cut).trans
        (Homotopy.ofEq (HomologicalComplex.truncGEMap_id L
          (ComplexShape.embeddingUpIntGE cut))))

/-- The upper equivalence retains the canonical native map as its forward map. -/
@[simp]
theorem smartTruncLE_hom (e : _root_.HomotopyEquiv K L) (cut : ℤ) :
    (e.smartTruncLE cut).hom = CochainComplex.truncLEMap e.hom cut := rfl

/-- The lower equivalence retains the canonical native map as its forward map. -/
@[simp]
theorem smartTruncGE_hom (e : _root_.HomotopyEquiv K L) (cut : ℤ) :
    (e.smartTruncGE cut).hom = CochainComplex.truncGEMap e.hom cut := rfl

end HomotopyEquiv

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive]
  {K L : CochainComplex C ℤ} {f g : K ⟶ L}

local notation "c" => ComplexShape.up ℤ

/-- An additive coefficient functor preserves the upper truncated homotopy
after truncation has been formed. No preservation of kernels is needed. -/
def mapSmartTruncLEHomotopy (h : _root_.Homotopy f g) (cut : ℤ) :
    _root_.Homotopy
      ((F.mapHomologicalComplex c).map (truncLEMap f cut))
      ((F.mapHomologicalComplex c).map (truncLEMap g cut)) :=
  F.mapHomotopy (h.smartTruncLE cut)

/-- An additive coefficient functor preserves the lower truncated homotopy
after truncation has been formed. No preservation of cokernels is needed. -/
def mapSmartTruncGEHomotopy (h : _root_.Homotopy f g) (cut : ℤ) :
    _root_.Homotopy
      ((F.mapHomologicalComplex c).map (truncGEMap f cut))
      ((F.mapHomologicalComplex c).map (truncGEMap g cut)) :=
  F.mapHomotopy (h.smartTruncGE cut)

/-- The mapped upper component is the image of the actual new stage homotopy. -/
theorem mapSmartTruncLEHomotopy_hom (h : _root_.Homotopy f g) (cut n m : ℤ) :
    (mapSmartTruncLEHomotopy F h cut).hom n m =
      F.map ((h.smartTruncLE cut).hom n m) := rfl

/-- The mapped lower component is the image of the actual new stage homotopy. -/
theorem mapSmartTruncGEHomotopy_hom (h : _root_.Homotopy f g) (cut n m : ℤ) :
    (mapSmartTruncGEHomotopy F h cut).hom n m =
      F.map ((h.smartTruncGE cut).hom n m) := rfl

/-- Homology of an additive coefficient image sees equal upper truncated maps. -/
theorem homologyMap_map_smartTruncLE_eq (h : _root_.Homotopy f g) (cut n : ℤ) :
    homologyMap ((F.mapHomologicalComplex c).map (truncLEMap f cut)) n =
      homologyMap ((F.mapHomologicalComplex c).map (truncLEMap g cut)) n :=
  (mapSmartTruncLEHomotopy F h cut).homologyMap_eq n

/-- Homology of an additive coefficient image sees equal lower truncated maps. -/
theorem homologyMap_map_smartTruncGE_eq (h : _root_.Homotopy f g) (cut n : ℤ) :
    homologyMap ((F.mapHomologicalComplex c).map (truncGEMap f cut)) n =
      homologyMap ((F.mapHomologicalComplex c).map (truncGEMap g cut)) n :=
  (mapSmartTruncGEHomotopy F h cut).homologyMap_eq n

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- Arbitrary coefficient natural transformations intertwine the mapped upper
homotopy components. The source and target objects remain the actual cuts. -/
theorem mapSmartTruncLEHomotopy_coefficient_naturality
    (h : _root_.Homotopy f g) (cut n m : ℤ) :
    α.app ((K.truncLE cut).X n) ≫ (mapSmartTruncLEHomotopy G h cut).hom n m =
      (mapSmartTruncLEHomotopy F h cut).hom n m ≫ α.app ((L.truncLE cut).X m) := by
  exact (α.naturality ((h.smartTruncLE cut).hom n m)).symm

/-- Arbitrary coefficient natural transformations intertwine the mapped lower
homotopy components, without an exactness assumption on the functors. -/
theorem mapSmartTruncGEHomotopy_coefficient_naturality
    (h : _root_.Homotopy f g) (cut n m : ℤ) :
    α.app ((K.truncGE cut).X n) ≫ (mapSmartTruncGEHomotopy G h cut).hom n m =
      (mapSmartTruncGEHomotopy F h cut).hom n m ≫ α.app ((L.truncGE cut).X m) := by
  exact (α.naturality ((h.smartTruncGE cut).hom n m)).symm

end CochainComplex
