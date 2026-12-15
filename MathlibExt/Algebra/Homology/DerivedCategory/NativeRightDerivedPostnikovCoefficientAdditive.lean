/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovGradedCoefficient
import Mathlib.Tactic

/-!
# Additivity of original right-derived Postnikov coefficient maps

Native right derivation is additive on coefficient transformations.
The actual interval readers and original image and quotient projections
transfer that additivity to page two, filtration levels and graded pieces.
The doubled identity consequently acts as the actual doubled identity on
all original page-two and finite image/graded objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.Preadditive

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α β : F ⟶ G)

/-- The underlying original right-derived homology coefficient map is additive. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_hom_add
    (X : DerivedCategory.Plus C) (n : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient (α+β) X n).hom =
      (nativeRightDerivedPostnikovFilteredCoefficient α X n).hom +
        (nativeRightDerivedPostnikovFilteredCoefficient β X n).hom := by
  simp only [nativeRightDerivedPostnikovFilteredCoefficient_hom,
    NatTrans.rightDerivedFunctorPlus_add, NatTrans.add_app, Functor.map_add]

/-- Every original image level retains coefficient additivity through
its actual monic inclusion into the original target. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_app_add
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient (α+β) X n).natTrans.app q =
      (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app q +
        (nativeRightDerivedPostnikovFilteredCoefficient β X n).natTrans.app q := by
  apply (cancel_mono (nativeRightDerivedPostnikovFilteredObject G X n).filtration.ι.app q).1
  rw [add_comp, (nativeRightDerivedPostnikovFilteredCoefficient (α+β) X n).comm q,
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).comm q,
    (nativeRightDerivedPostnikovFilteredCoefficient β X n).comm q]
  simp only [nativeRightDerivedPostnikovFilteredCoefficient_hom_add, comp_add]

/-- Every original graded quotient retains coefficient additivity
through its actual epimorphic quotient projection. -/
@[simp]
theorem nativeRightDerivedPostnikovGradeCoefficient_add
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovGradeCoefficient (α+β) n q).app X =
      (nativeRightDerivedPostnikovGradeCoefficient α n q).app X +
        (nativeRightDerivedPostnikovGradeCoefficient β n q).app X := by
  apply (cancel_epi (nativeRightDerivedPostnikovGradeπ F X n q)).1
  rw [comp_add, ← nativeRightDerivedPostnikovGradeπ_coefficient (α+β) X n q,
    ← nativeRightDerivedPostnikovGradeπ_coefficient α X n q,
    ← nativeRightDerivedPostnikovGradeπ_coefficient β X n q,
    nativeRightDerivedPostnikovFilteredCoefficient_app_add, add_comp]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two coefficient map is additive, as read by the
original adjacent-interval isomorphism. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientPageTwo_add
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans (α+β) 2 (by omega)).app X).f (p,q) =
      ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app X).f (p,q) +
        ((nativeRightDerivedPostnikovCoefficientPageNatTrans β 2 (by omega)).app X).f (p,q) := by
  apply (cancel_mono (nativeRightDerivedPostnikovPageTwoIntervalIso G X p q).hom).1
  rw [add_comp, nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso,
    nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso,
    nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso]
  simp only [NatTrans.rightDerivedFunctorPlus_add, NatTrans.add_app,
    Functor.map_add, comp_add]

unseal Abelian.SpectralObject.spectralSequence in
/-- The doubled original coefficient identity is the actual doubled
identity on every original native page-two term. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientPageTwo_double_id
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans (𝟙 F + 𝟙 F) 2 (by omega)).app X).f (p,q) =
      𝟙 (((nativeRightDerivedPostnikovSpectralSequence F X).page 2).X (p,q)) +
        𝟙 (((nativeRightDerivedPostnikovSpectralSequence F X).page 2).X (p,q)) := by
  simp only [nativeRightDerivedPostnikovCoefficientPageTwo_add,
    nativeRightDerivedPostnikovCoefficientPageNatTrans_id, NatTrans.id_app,
    HomologicalComplex.id_f]

/-- The doubled original coefficient identity is the actual doubled
identity on every original filtration level. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_double_id
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient (𝟙 F + 𝟙 F) X n).natTrans.app q =
      𝟙 ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj q) +
        𝟙 ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj q) := by
  simp only [nativeRightDerivedPostnikovFilteredCoefficient_app_add,
    nativeRightDerivedPostnikovFilteredCoefficient_id, FilteredObject.id_natTrans,
    NatTrans.id_app]

/-- The doubled original coefficient identity is the actual doubled
identity on every original graded quotient. -/
@[simp]
theorem nativeRightDerivedPostnikovGradeCoefficient_double_id
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovGradeCoefficient (𝟙 F + 𝟙 F) n q).app X =
      𝟙 ((nativeRightDerivedPostnikovGradeFunctor F n q).obj X) +
        𝟙 ((nativeRightDerivedPostnikovGradeFunctor F n q).obj X) := by
  simp only [nativeRightDerivedPostnikovGradeCoefficient_add,
    nativeRightDerivedPostnikovGradeCoefficient_id, NatTrans.id_app]

end CategoryTheory.Functor
