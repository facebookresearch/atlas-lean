/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Extend

/-!
# Extension of native cofiber descendants

The canonical incoming-closed cofiber comparison preserves a descendant
with any specified target null homotopy. Native Homotopy.extend supplies
the extended null homotopy. The statement is valid without a global
predecessor condition in either shape and preserves the actual related
source and target component maps.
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
  (e : c.Embedding c') [e.IsTruncLE]
  {F G K : HomologicalComplex C c} (φ : F ⟶ G) (α : G ⟶ K)
  (H : Homotopy (φ ≫ α) 0)

/-- The specified null homotopy extended by the native homotopy operation. -/
def extendDescNullHomotopy :
    Homotopy (HomologicalComplex.extendMap φ e ≫ HomologicalComplex.extendMap α e) 0 :=
  (Homotopy.ofEq (HomologicalComplex.extendMap_comp φ α e).symm).trans
    ((H.extend e).trans (Homotopy.ofEq (HomologicalComplex.extendMap_zero (K := F) (L := K) e)))

@[simp]
theorem extendDescNullHomotopy_hom (i j : ι) :
    (extendDescNullHomotopy e φ α H).hom (e.f i) (e.f j) =
      (F.extendXIso e rfl).hom ≫ H.hom i j ≫ (K.extendXIso e rfl).inv := by
  simp [extendDescNullHomotopy, Homotopy.trans, Homotopy.ofEq, Homotopy.extend_hom_eq]

/-- The original canonical object comparison commutes with the native
descendant for the extended target map and specified homotopy. -/
@[reassoc]
theorem extendIso_hom_desc_anyShape :
    (extendIso φ e).hom ≫ HomologicalComplex.extendMap (desc φ α H) e =
      desc (HomologicalComplex.extendMap φ e) (HomologicalComplex.extendMap α e)
        (extendDescNullHomotopy e φ α H) := by
  ext j'
  by_cases hj : c'.Rel j' (c'.next j')
  · apply ext_from_X (HomologicalComplex.extendMap φ e) (c'.next j') j' hj
    · by_cases hi' : ∃ i, e.f i = c'.next j'
      · obtain ⟨i, hi⟩ := hi'
        have hrel : c'.Rel j' (e.f i) := by
          rw [hi]
          exact hj
        obtain ⟨j, hj'⟩ := e.mem_prev hrel
        subst j'
        have hji : c.Rel j i := (e.rel_iff j i).1 hrel
        rw [← hi]
        rw [inlX_extendIso_hom_f_assoc φ e i j hji,
          HomologicalComplex.extendMap_f (desc φ α H) e rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, inlX_desc_f,
          inlX_desc_f_assoc, extendDescNullHomotopy_hom]
      · exact (F.isZero_extend_X e (c'.next j')
          (by simpa only [not_exists] using hi')).eq_of_src _ _
    · have hh := HomologicalComplex.congr_hom (inr_extendIso_hom φ e) j'
      change inrX (HomologicalComplex.extendMap φ e) j' ≫ (extendIso φ e).hom.f j' =
        (HomologicalComplex.extendMap (inr φ) e).f j' at hh
      rw [hh]
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.extendMap_comp, inr_desc,
        inrX_desc_f]
  · apply ext_from_X' (HomologicalComplex.extendMap φ e) j' hj
    have hh := HomologicalComplex.congr_hom (inr_extendIso_hom φ e) j'
    change inrX (HomologicalComplex.extendMap φ e) j' ≫ (extendIso φ e).hom.f j' =
      (HomologicalComplex.extendMap (inr φ) e).f j' at hh
    rw [hh]
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.extendMap_comp, inr_desc,
      inrX_desc_f]

end HomologicalComplex.homotopyCofiber
