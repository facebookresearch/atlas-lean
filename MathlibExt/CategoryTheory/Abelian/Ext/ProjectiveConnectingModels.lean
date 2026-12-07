/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveYonedaProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionYonedaProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.ConnectingYonedaProducts

/-!
# Projective and injective models of connecting products

The projective and injective resolution readers give an additive
comparison of their homogeneous cohomology classes. This comparison
respects products in all nonnegative degrees.

The class of a short exact sequence has a projective representative
through the same reader. Its product computes the standard source
connecting map with the factor `(-1)^(n + 1)`. If the middle object is
projective, the positive-degree dimension-shift isomorphism transports
to the projective cohomology model through the same readers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C}

/-- Compare projective and injective homogeneous classes through their augmentation readers. -/
def projectiveInjectiveYonedaComparison (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) ≃+
      CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) :=
  (projectiveYonedaEquiv P Q n).trans (injectiveYonedaEquiv I J n).symm

/-- The two models read the same Ext class. -/
theorem projectiveInjectiveYonedaComparison_read (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    injectiveYonedaReader I J n (projectiveInjectiveYonedaComparison P Q I J n a) =
      projectiveYonedaReader P Q n a := by
  simp only [projectiveInjectiveYonedaComparison, AddEquiv.trans_apply,
    ← injectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply, projectiveYonedaEquiv_apply]

/-- Changing resolution models preserves positive as well as degree-zero products. -/
theorem projectiveInjectiveYonedaComparison_comp (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (R : ProjectiveResolution Z)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (K : InjectiveResolution Z)
    (p q : ℕ) (a : CohomologyClass P.cochainComplex Q.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex R.cochainComplex (q : ℤ)) :
    projectiveInjectiveYonedaComparison P R I K (p + q) (a.comp b (by omega)) =
      (projectiveInjectiveYonedaComparison P Q I J p a).comp
        (projectiveInjectiveYonedaComparison Q R J K q b) (by omega) := by
  apply (injectiveYonedaEquiv I K (p + q)).injective
  simp only [injectiveYonedaEquiv_apply, projectiveInjectiveYonedaComparison_read,
    injectiveYonedaReader_comp, projectiveYonedaReader_comp]

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The projective homogeneous representative of a short exact sequence's Ext class. -/
def projectiveConnectingClass (P₃ : ProjectiveResolution S.X₃)
    (P₁ : ProjectiveResolution S.X₁) :
    CohomologyClass P₃.cochainComplex P₁.cochainComplex 1 :=
  (projectiveYonedaEquiv P₃ P₁ 1).symm hS.extClass

/-- Reading the connecting representative returns the original extension class. -/
@[simp]
theorem projectiveConnectingClass_read (P₃ : ProjectiveResolution S.X₃)
    (P₁ : ProjectiveResolution S.X₁) :
    projectiveYonedaReader P₃ P₁ 1 (projectiveConnectingClass hS P₃ P₁) = hS.extClass := by
  simp only [projectiveConnectingClass, ← projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

/-- The source connecting map is computed by the projective product with its standard sign. -/
theorem δ_projective_product (P₃ : ProjectiveResolution S.X₃)
    (P₁ : ProjectiveResolution S.X₁) (Q : ProjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P₁.cochainComplex Q.cochainComplex (n : ℤ)) :
    Ext.δ hS n (1 + n) (by omega) (projectiveYonedaReader P₁ Q n a) =
      Int.negOnePow (1 + n : ℕ) •
        projectiveYonedaReader P₃ Q (1 + n)
          ((projectiveConnectingClass hS P₃ P₁).comp a (by omega)) := by
  rw [projectiveYonedaReader_comp, projectiveConnectingClass_read]
  rfl

/-- The connecting representative agrees with the injective representative through the model comparison. -/
theorem projectiveConnectingClass_compare (P₃ : ProjectiveResolution S.X₃)
    (P₁ : ProjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃)
    (I₁ : InjectiveResolution S.X₁) :
    projectiveInjectiveYonedaComparison P₃ P₁ I₃ I₁ 1
        (projectiveConnectingClass hS P₃ P₁) =
      (injectiveYonedaEquiv I₃ I₁ 1).symm hS.extClass := by
  simp only [projectiveInjectiveYonedaComparison, projectiveConnectingClass,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- The standard source boundary formula remains the same after changing resolution models. -/
theorem δ_projective_injective_product (P₃ : ProjectiveResolution S.X₃)
    (P₁ : ProjectiveResolution S.X₁) (Q : ProjectiveResolution Y)
    (I₃ : InjectiveResolution S.X₃) (I₁ : InjectiveResolution S.X₁)
    (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P₁.cochainComplex Q.cochainComplex (n : ℤ)) :
    Ext.δ hS n (1 + n) (by omega) (projectiveYonedaReader P₁ Q n a) =
      Int.negOnePow (1 + n : ℕ) • injectiveYonedaReader I₃ J (1 + n)
        (((injectiveYonedaEquiv I₃ I₁ 1).symm hS.extClass).comp
          (projectiveInjectiveYonedaComparison P₁ Q I₁ J n a) (by omega)) := by
  rw [δ_projective_product hS P₃ P₁ Q n a,
    ← projectiveInjectiveYonedaComparison_read P₃ Q I₃ J (1 + n),
    projectiveInjectiveYonedaComparison_comp, projectiveConnectingClass_compare]

private def sourceShiftAddEquiv [Projective S.X₂] (n : ℕ) (hn : 0 < n) :
    Ext.{w} S.X₁ Y n ≃+ Ext.{w} S.X₃ Y (n + 1) where
  toFun a := (standardDimensionShiftIso hS Y n hn).hom.hom a
  invFun a := (standardDimensionShiftIso hS Y n hn).inv.hom a
  left_inv a := by
    simpa using congrArg (fun f => f.hom a) (standardDimensionShiftIso hS Y n hn).hom_inv_id
  right_inv a := by
    simpa using congrArg (fun f => f.hom a) (standardDimensionShiftIso hS Y n hn).inv_hom_id
  map_add' a b := map_add (standardDimensionShiftIso hS Y n hn).hom.hom a b

/-- Positive dimension shifting gives an equivalence of projective cohomology models. -/
def projectiveDimensionShift [Projective S.X₂]
    (P₃ : ProjectiveResolution S.X₃) (P₁ : ProjectiveResolution S.X₁)
    (Q : ProjectiveResolution Y) (n : ℕ) (hn : 0 < n) :
    CohomologyClass P₁.cochainComplex Q.cochainComplex (n : ℤ) ≃+
      CohomologyClass P₃.cochainComplex Q.cochainComplex ((n + 1 : ℕ) : ℤ) :=
  (projectiveYonedaEquiv P₁ Q n).trans
    ((sourceShiftAddEquiv hS n hn).trans (projectiveYonedaEquiv P₃ Q (n + 1)).symm)

/-- Reading the projective dimension shift gives the standard source connecting map. -/
theorem projectiveDimensionShift_read [Projective S.X₂]
    (P₃ : ProjectiveResolution S.X₃) (P₁ : ProjectiveResolution S.X₁)
    (Q : ProjectiveResolution Y) (n : ℕ) (hn : 0 < n)
    (a : CohomologyClass P₁.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P₃ Q (n + 1) (projectiveDimensionShift hS P₃ P₁ Q n hn a) =
      Ext.δ hS n (n + 1) rfl (projectiveYonedaReader P₁ Q n a) := by
  simp only [projectiveDimensionShift, AddEquiv.trans_apply, ← projectiveYonedaEquiv_apply,
    AddEquiv.apply_symm_apply]
  rfl

/-- The inverse model shift is the inverse of the same standard dimension-shift isomorphism. -/
theorem projectiveDimensionShift_symm_read [Projective S.X₂]
    (P₃ : ProjectiveResolution S.X₃) (P₁ : ProjectiveResolution S.X₁)
    (Q : ProjectiveResolution Y) (n : ℕ) (hn : 0 < n)
    (a : CohomologyClass P₃.cochainComplex Q.cochainComplex ((n + 1 : ℕ) : ℤ)) :
    projectiveYonedaReader P₁ Q n ((projectiveDimensionShift hS P₃ P₁ Q n hn).symm a) =
      (standardDimensionShiftIso hS Y n hn).inv.hom (projectiveYonedaReader P₃ Q (n + 1) a) := by
  simp only [projectiveDimensionShift, AddEquiv.symm_trans_apply, AddEquiv.trans_apply,
    ← projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]
  rfl

end CategoryTheory.Abelian.Ext
