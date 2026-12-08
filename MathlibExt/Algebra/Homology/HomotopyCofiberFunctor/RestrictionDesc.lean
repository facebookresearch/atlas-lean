/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Restriction
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyClosed

/-!
# Closed-image restriction of native cofiber descendants

The canonical cofiber restriction comparison preserves a descendant
with a specified target null homotopy when the embedding is closed under
incoming and outgoing edges. The object comparison still uses its
original outgoing-closure hypothesis; incoming closure restricts the
actual homotopy. No predecessor condition is added.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncGE] [e.IsTruncLE]
  {F G K : HomologicalComplex C c'} (φ : F ⟶ G) (α : G ⟶ K)
  (H : Homotopy (φ ≫ α) 0)

/-- The given target null homotopy restricted by the native image components. -/
def restrictionDescNullHomotopyClosed :
    Homotopy (HomologicalComplex.restrictionMap φ e ≫ HomologicalComplex.restrictionMap α e) 0 :=
  (Homotopy.ofEq (HomologicalComplex.restrictionMap_comp φ α e).symm).trans
    ((Homotopy.restrictClosed e H).trans (Homotopy.ofEq (by simp)))

@[simp]
theorem restrictionDescNullHomotopyClosed_hom (i j : ι) :
    (restrictionDescNullHomotopyClosed e φ α H).hom i j = H.hom (e.f i) (e.f j) := by
  simp [restrictionDescNullHomotopyClosed, Homotopy.trans, Homotopy.ofEq]

/-- The canonical object comparison commutes with the restricted native
descendant on the actual target map and null homotopy. -/
@[reassoc]
theorem restrictionIso_hom_desc_anyShape_closed :
    (restrictionIso φ e).hom ≫
      desc (HomologicalComplex.restrictionMap φ e) (HomologicalComplex.restrictionMap α e)
        (restrictionDescNullHomotopyClosed e φ α H) =
      HomologicalComplex.restrictionMap (desc φ α H) e := by
  ext i
  apply (cancel_epi ((homotopyCofiber φ).restrictionXIso e rfl).inv).1
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (e.f (c.next i)) (e.f i) (e.rel hi)
    · rw [inlX_restrictionIso_hom_f_assoc φ e (c.next i) i hi,
        HomologicalComplex.restrictionMap_f' (desc φ α H) e rfl,
        inlX_desc_f, inlX_desc_f_assoc, restrictionDescNullHomotopyClosed_hom]
      simp [Category.assoc]
    · rw [inrX_restrictionIso_hom_f_assoc φ e i,
        HomologicalComplex.restrictionMap_f' (desc φ α H) e rfl,
        inrX_desc_f, inrX_desc_f_assoc]
      simp [HomologicalComplex.restrictionMap, Category.assoc]
  · apply ext_from_X' φ (e.f i) (not_rel_next_of_not_rel_next e i hi)
    rw [inrX_restrictionIso_hom_f_assoc φ e i,
      HomologicalComplex.restrictionMap_f' (desc φ α H) e rfl,
      inrX_desc_f, inrX_desc_f_assoc]
    simp [HomologicalComplex.restrictionMap, Category.assoc]

end HomologicalComplex.homotopyCofiber
