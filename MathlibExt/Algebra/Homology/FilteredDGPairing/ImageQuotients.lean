/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageFiltration

/-!
# Quotients of cohomology image pieces

The relative image piece between two cuts is the native cokernel of
their ordered image inclusion. Original filtered cochain maps act on
these quotients, with their action determined by the quotient projection.
This is the associated-graded presentation used by endpoint windows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual image quotient between two ordered filtration cuts. -/
abbrev cohomologyImageQuotient (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) : C :=
  cokernel (cohomologyImageStep J n a b hab)

/-- The native quotient action of an original map of filtered cochain complexes. -/
def cohomologyImageQuotientMap {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a b : ℤ) (hab : a ≤ b) :
    cohomologyImageQuotient J n a b hab ⟶ cohomologyImageQuotient J' n a b hab :=
  cokernel.map (cohomologyImageStep J n a b hab) (cohomologyImageStep J' n a b hab)
    (cohomologyImageMap η n a) (cohomologyImageMap η n b)
    (cohomologyImageMap_ordered η n a b hab)

/-- The quotient action is computed on the actual image-quotient representatives. -/
@[reassoc (attr := simp)]
theorem cohomologyImageQuotientMap_projection {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a b : ℤ) (hab : a ≤ b) :
    cokernel.π (cohomologyImageStep J n a b hab) ≫ cohomologyImageQuotientMap η n a b hab =
      cohomologyImageMap η n b ≫ cokernel.π (cohomologyImageStep J' n a b hab) :=
  cokernel.π_desc _ _ _

/-- The identity filtered map acts identically on its cohomology image. -/
@[simp]
theorem cohomologyImageMap_id (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    cohomologyImageMap (𝟙 J) n a = 𝟙 _ := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J n a))).1
  simp only [cohomologyImageMap_inclusion, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp]

/-- Original coefficient-map composition is retained on cohomology images. -/
@[reassoc]
theorem cohomologyImageMap_comp {J J' J'' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (θ : J' ⟶ J'') (n a : ℤ) :
    cohomologyImageMap η n a ≫ cohomologyImageMap θ n a = cohomologyImageMap (η ≫ θ) n a := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J'' n a))).1
  simp only [Category.assoc, cohomologyImageMap_inclusion, cohomologyImageMap_inclusion_assoc,
    NatTrans.comp_app, HomologicalComplex.homologyMap_comp]

/-- The identity filtered map acts identically on the associated image quotient. -/
@[simp]
theorem cohomologyImageQuotientMap_id (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) : cohomologyImageQuotientMap (𝟙 J) n a b hab = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (cohomologyImageStep J n a b hab))).1
  simp only [cohomologyImageQuotientMap_projection, cohomologyImageMap_id,
    Category.id_comp, Category.comp_id]

/-- Original coefficient-map composition is retained on the associated image quotient. -/
@[reassoc]
theorem cohomologyImageQuotientMap_comp {J J' J'' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (θ : J' ⟶ J'') (n a b : ℤ) (hab : a ≤ b) :
    cohomologyImageQuotientMap η n a b hab ≫ cohomologyImageQuotientMap θ n a b hab =
      cohomologyImageQuotientMap (η ≫ θ) n a b hab := by
  apply (cancel_epi (cokernel.π (cohomologyImageStep J n a b hab))).1
  rw [← Category.assoc, cohomologyImageQuotientMap_projection, Category.assoc,
    cohomologyImageQuotientMap_projection, ← Category.assoc,
    cohomologyImageMap_comp, cohomologyImageQuotientMap_projection]

end HomologicalComplex.DGCochainPairing.Filtered
