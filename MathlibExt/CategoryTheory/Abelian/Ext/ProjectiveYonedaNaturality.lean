/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveConnectingModels

/-!
# Naturality and changes of projective Yoneda models

Augmented morphisms of projective resolutions act by precomposition in
the source and postcomposition in the coefficient. The homogeneous reader
sends these maps to the corresponding Ext actions.

Changing both projective resolutions is therefore computed by the
augmented comparison maps. The resulting additive equivalence preserves
homogeneous products and the connecting representatives of short exact
sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z : C}

private theorem extReader_precomp (P' : ProjectiveResolution X') (P : ProjectiveResolution X)
    {f : X' ⟶ X} (φ : ProjectiveResolution.Hom P' P f) (n : ℕ)
    (b : CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) :
    P'.extEquivCohomologyClass.symm
        ((CohomologyClass.mk (Cocycle.ofHom φ.hom')).comp b (zero_add (n : ℤ))) =
      (Ext.mk₀ f).comp (P.extEquivCohomologyClass.symm b) (zero_add n) := by
  obtain ⟨g, hg, hclass⟩ := P.extMk_surjective (P.extEquivCohomologyClass.symm b) (n + 1) rfl
  have hb : b = CohomologyClass.mk
      (Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ g)
        (by simp) (-((n + 1 : ℕ) : ℤ)) (by omega)
        (by simpa [P.cochainComplex_d _ _ (n + 1) n rfl rfl])) := by
    have h := congrArg P.extEquivCohomologyClass hclass
    simpa only [ProjectiveResolution.extEquivCohomologyClass_extMk,
      Equiv.apply_symm_apply] using h.symm
  rw [hb, CohomologyClass.mk_ofHom_comp]
  change P'.extEquivCohomologyClass.symm (CohomologyClass.mk
      ((Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ g)
        (by simp) (-((n + 1 : ℕ) : ℤ)) (by omega)
        (by simpa [P.cochainComplex_d _ _ (n + 1) n rfl rfl])).precomp φ.hom')) =
    (Ext.mk₀ f).comp (P.extMk g (n + 1) rfl hg) (zero_add n)
  rw [ProjectiveResolution.mk₀_comp_extMk g (n + 1) rfl hg φ]
  apply P'.extEquivCohomologyClass.injective
  simp only [Equiv.apply_symm_apply, ProjectiveResolution.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.toSingleMk_precomp]
  simp only [φ.hom'_f (-(n : ℤ)) n rfl, Category.assoc, Iso.inv_hom_id_assoc]

private theorem extReader_postcomp (P : ProjectiveResolution X) (n : ℕ)
    (b : CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ))
    (f : Y ⟶ Y') :
    P.extEquivCohomologyClass.symm
        (b.comp (CohomologyClass.mk (Cocycle.ofHom ((CochainComplex.singleFunctor C 0).map f)))
          (add_zero (n : ℤ))) =
      (P.extEquivCohomologyClass.symm b).comp (Ext.mk₀ f) (add_zero n) := by
  obtain ⟨g, hg, hclass⟩ := P.extMk_surjective (P.extEquivCohomologyClass.symm b) (n + 1) rfl
  have hb : b = CohomologyClass.mk
      (Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ g)
        (by simp) (-((n + 1 : ℕ) : ℤ)) (by omega)
        (by simpa [P.cochainComplex_d _ _ (n + 1) n rfl rfl])) := by
    have h := congrArg P.extEquivCohomologyClass hclass
    simpa only [ProjectiveResolution.extEquivCohomologyClass_extMk,
      Equiv.apply_symm_apply] using h.symm
  rw [hb, CohomologyClass.comp_mk_ofHom]
  change P.extEquivCohomologyClass.symm (CohomologyClass.mk
      ((Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ g)
        (by simp) (-((n + 1 : ℕ) : ℤ)) (by omega)
        (by simpa [P.cochainComplex_d _ _ (n + 1) n rfl rfl])).postcomp
          ((CochainComplex.singleFunctor C 0).map f))) =
    (P.extMk g (n + 1) rfl hg).comp (Ext.mk₀ f) (add_zero n)
  rw [ProjectiveResolution.extMk_comp_mk₀]
  apply P.extEquivCohomologyClass.injective
  simp only [Equiv.apply_symm_apply, ProjectiveResolution.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  rw [← Cocycle.toSingleMk_postcomp]
  simp only [Category.assoc]

private theorem reader_source (P' : ProjectiveResolution X') (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) {f : X' ⟶ X}
    (φ : ProjectiveResolution.Hom P' P f) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P' Q n
        ((CohomologyClass.mk (Cocycle.ofHom φ.hom')).comp a (zero_add (n : ℤ))) =
      (Ext.mk₀ f).comp (projectiveYonedaReader P Q n a) (zero_add n) := by
  change P'.extEquivCohomologyClass.symm
      (((CohomologyClass.mk (Cocycle.ofHom φ.hom')).comp a (zero_add (n : ℤ))).comp
        (CohomologyClass.mk (Cocycle.ofHom Q.π')) (add_zero (n : ℤ))) = _
  rw [CohomologyClass.comp_assoc (CohomologyClass.mk (Cocycle.ofHom φ.hom')) a
    (CohomologyClass.mk (Cocycle.ofHom Q.π')) (zero_add (n : ℤ)) (add_zero (n : ℤ)) (by omega)]
  exact extReader_precomp P' P φ n
    (a.comp (CohomologyClass.mk (Cocycle.ofHom Q.π')) (add_zero (n : ℤ)))

private theorem reader_coefficient (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y') {f : Y ⟶ Y'}
    (φ : ProjectiveResolution.Hom Q Q' f) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P Q' n
        (a.comp (CohomologyClass.mk (Cocycle.ofHom φ.hom')) (add_zero (n : ℤ))) =
      (projectiveYonedaReader P Q n a).comp (Ext.mk₀ f) (add_zero n) := by
  obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective a
  rw [CohomologyClass.comp_mk_ofHom, projectiveYonedaReader_mk, projectiveYonedaReader_mk]
  have hpost : (a.postcomp φ.hom').postcomp Q'.π' =
      (a.postcomp Q.π').postcomp ((CochainComplex.singleFunctor C 0).map f) := by
    apply Subtype.ext
    change (a.1.comp (Cochain.ofHom φ.hom') (add_zero (n : ℤ))).comp
        (Cochain.ofHom Q'.π') (add_zero (n : ℤ)) =
      (a.1.comp (Cochain.ofHom Q.π') (add_zero (n : ℤ))).comp
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map f)) (add_zero (n : ℤ))
    rw [Cochain.comp_assoc a.1 (Cochain.ofHom φ.hom') (Cochain.ofHom Q'.π')
      (add_zero (n : ℤ)) (zero_add 0) (by omega)]
    rw [← Cochain.ofHom_comp, φ.hom'_comp_π', Cochain.ofHom_comp]
    exact (Cochain.comp_assoc a.1 (Cochain.ofHom Q.π')
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map f))
        (add_zero (n : ℤ)) (zero_add 0) (by omega)).symm
  rw [hpost]
  rw [← CohomologyClass.comp_mk_ofHom]
  exact extReader_postcomp P n (CohomologyClass.mk (a.postcomp Q.π')) f

/-- Augmented source and coefficient maps commute with the homogeneous projective reader. -/
theorem projectiveYonedaReader_naturality (P' : ProjectiveResolution X')
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    {f : X' ⟶ X} {g : Y ⟶ Y'} (φ : ProjectiveResolution.Hom P' P f)
    (ψ : ProjectiveResolution.Hom Q Q' g) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P' Q' n
        (((CohomologyClass.mk (Cocycle.ofHom φ.hom')).comp a (zero_add (n : ℤ))).comp
          (CohomologyClass.mk (Cocycle.ofHom ψ.hom')) (add_zero (n : ℤ))) =
      ((Ext.mk₀ f).comp (projectiveYonedaReader P Q n a) (zero_add n)).comp
        (Ext.mk₀ g) (add_zero n) := by
  rw [reader_coefficient, reader_source]

/-- Change both projective resolutions through their augmentation-based readers. -/
def projectiveYonedaModelComparison (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y) (n : ℕ) :
    CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) ≃+
      CohomologyClass P'.cochainComplex Q'.cochainComplex (n : ℤ) :=
  (projectiveYonedaEquiv P Q n).trans (projectiveYonedaEquiv P' Q' n).symm

/-- The model comparison reads the same Ext class. -/
theorem projectiveYonedaModelComparison_read (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P' Q' n (projectiveYonedaModelComparison P Q P' Q' n a) =
      projectiveYonedaReader P Q n a := by
  simp only [projectiveYonedaModelComparison, AddEquiv.trans_apply,
    ← projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

/-- Any augmented identity comparisons compute the model change by their actual cochain maps. -/
theorem projectiveYonedaModelComparison_apply (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y)
    (φ : ProjectiveResolution.Hom P' P (𝟙 X)) (ψ : ProjectiveResolution.Hom Q Q' (𝟙 Y)) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaModelComparison P Q P' Q' n a =
      ((CohomologyClass.mk (Cocycle.ofHom φ.hom')).comp a (zero_add (n : ℤ))).comp
        (CohomologyClass.mk (Cocycle.ofHom ψ.hom')) (add_zero (n : ℤ)) := by
  apply (projectiveYonedaEquiv P' Q' n).injective
  simp only [projectiveYonedaEquiv_apply, projectiveYonedaModelComparison_read]
  rw [projectiveYonedaReader_naturality, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

/-- Model changes preserve the homogeneous product with its common intermediate resolution. -/
theorem projectiveYonedaModelComparison_comp (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (R : ProjectiveResolution Z)
    (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y) (R' : ProjectiveResolution Z)
    (p q : ℕ) (a : CohomologyClass P.cochainComplex Q.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex R.cochainComplex (q : ℤ)) :
    projectiveYonedaModelComparison P R P' R' (p + q) (a.comp b (by omega)) =
      (projectiveYonedaModelComparison P Q P' Q' p a).comp
        (projectiveYonedaModelComparison Q R Q' R' q b) (by omega) := by
  apply (projectiveYonedaEquiv P' R' (p + q)).injective
  simp only [projectiveYonedaEquiv_apply, projectiveYonedaModelComparison_read,
    projectiveYonedaReader_comp]

/-- The extension class representative changes by the same projective model comparison. -/
theorem projectiveConnectingClass_modelComparison {S : ShortComplex C} (hS : S.ShortExact)
    (P₃ P₃' : ProjectiveResolution S.X₃) (P₁ P₁' : ProjectiveResolution S.X₁) :
    projectiveYonedaModelComparison P₃ P₁ P₃' P₁' 1 (projectiveConnectingClass hS P₃ P₁) =
      projectiveConnectingClass hS P₃' P₁' := by
  apply (projectiveYonedaEquiv P₃' P₁' 1).injective
  simp only [projectiveYonedaEquiv_apply, projectiveYonedaModelComparison_read,
    projectiveConnectingClass_read]

end CategoryTheory.Abelian.Ext
