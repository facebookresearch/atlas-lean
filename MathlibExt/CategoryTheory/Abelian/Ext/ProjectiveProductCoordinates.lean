/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveYonedaProducts

/-!
# Components of products on projective resolutions

A homogeneous lift of degree `p`, followed by a resolution cocycle of
degree `q`, is represented in degree `p + q` by the corresponding component
of the lift followed by the cocycle. The cycle equation for this component
follows from the closed homogeneous product. Its Ext class is independent
of the representative chosen for the lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C}

/-- The component of a homogeneous projective lift at the sum of the two degrees. -/
def projectiveProductComponent (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (p q : ℕ) (a : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ)) :
    P.complex.X (p + q) ⟶ Q.complex.X q :=
  (P.cochainComplexXIso (-((p + q : ℕ) : ℤ)) (p + q) rfl).inv ≫
    a.1.v (-((p + q : ℕ) : ℤ)) (-(q : ℤ)) (by omega) ≫
    (Q.cochainComplexXIso (-(q : ℤ)) q rfl).hom

private def singleProductCocycle (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (p q : ℕ) (a : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (f : Q.complex.X q ⟶ Z) (hf : Q.complex.d (q + 1) q ≫ f = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z) ((p + q : ℕ) : ℤ) :=
  a.comp (Cocycle.toSingleMk ((Q.cochainComplexXIso (-(q : ℤ)) q rfl).hom ≫ f)
    (by simp) (-((q + 1 : ℕ) : ℤ)) (by omega)
    (by simpa [Q.cochainComplex_d _ _ (q + 1) q rfl rfl])) (by omega)

private theorem singleProductCocycle_component (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (a : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (f : Q.complex.X q ⟶ Z) (hf : Q.complex.d (q + 1) q ≫ f = 0) :
    Cochain.toSingleEquiv (show -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega)
        (singleProductCocycle P Q p q a f hf).1 =
      a.1.v (-((p + q : ℕ) : ℤ)) (-(q : ℤ)) (by omega) ≫
        (Q.cochainComplexXIso (-(q : ℤ)) q rfl).hom ≫ f := by
  change (a.1.comp
      (Cochain.toSingleMk ((Q.cochainComplexXIso (-(q : ℤ)) q rfl).hom ≫ f)
        (show -(q : ℤ) + (q : ℤ) = 0 by omega)) (by omega)).v
      (-((p + q : ℕ) : ℤ)) 0 (by omega) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z).hom = _
  rw [Cochain.comp_v a.1 _ (by omega) (-((p + q : ℕ) : ℤ)) (-(q : ℤ)) 0
    (by omega) (by omega), Cochain.toSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The closed homogeneous product gives the component's resolution cycle equation. -/
theorem projectiveProductComponent_cycle (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (a : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (f : Q.complex.X q ⟶ Z) (hf : Q.complex.d (q + 1) q ≫ f = 0) :
    P.complex.d (p + q + 1) (p + q) ≫ projectiveProductComponent P Q p q a ≫ f = 0 := by
  obtain ⟨g, hg, hprod⟩ := Cocycle.toSingleMk_surjective
    (singleProductCocycle P Q p q a f hf) (-((p + q : ℕ) : ℤ)) (by omega)
      (-((p + q + 1 : ℕ) : ℤ)) (by omega)
  have hcomponent := congrArg
    (fun z : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z)
      ((p + q : ℕ) : ℤ) => Cochain.toSingleEquiv (show
        -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega) z.1) hprod
  change Cochain.toSingleEquiv (show -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega)
    (Cochain.toSingleMk g (by omega)) = _ at hcomponent
  rw [Cochain.toSingleEquiv_toSingleMk, singleProductCocycle_component] at hcomponent
  rw [hcomponent] at hg
  rw [P.cochainComplex_d _ _ (p + q + 1) (p + q) rfl rfl] at hg
  apply (cancel_epi (P.cochainComplexXIso (-((p + q + 1 : ℕ) : ℤ)) (p + q + 1) rfl).hom).1
  simpa only [projectiveProductComponent, Category.assoc, Iso.inv_hom_id_assoc,
    Category.id_comp, comp_zero] using hg

/-- Multiplication by a positive-degree lift is computed by the component at the total degree. -/
theorem projectiveYonedaReader_comp_extMk (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (a : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (f : Q.complex.X q ⟶ Z) (hf : Q.complex.d (q + 1) q ≫ f = 0) :
    (projectiveYonedaReader P Q p (CohomologyClass.mk a)).comp
        (Q.extMk f (q + 1) rfl hf) rfl =
      P.extMk (projectiveProductComponent P Q p q a ≫ f) (p + q + 1) rfl
        (projectiveProductComponent_cycle P Q p q a f hf) := by
  change (projectiveYonedaReader P Q p (CohomologyClass.mk a)).comp
      (Q.extEquivCohomologyClass.symm (CohomologyClass.mk
        (Cocycle.toSingleMk ((Q.cochainComplexXIso (-(q : ℤ)) q rfl).hom ≫ f)
          (by simp) (-((q + 1 : ℕ) : ℤ)) (by omega)
          (by simpa [Q.cochainComplex_d _ _ (q + 1) q rfl rfl])))) rfl = _
  rw [projectiveYonedaReader_comp_ext, CohomologyClass.comp_mk]
  change P.extEquivCohomologyClass.symm (CohomologyClass.mk
      (singleProductCocycle P Q p q a f hf)) = _
  apply P.extEquivCohomologyClass.injective
  simp only [Equiv.apply_symm_apply, ProjectiveResolution.extEquivCohomologyClass_extMk]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  apply (Cochain.toSingleEquiv (show
    -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega)).injective
  change Cochain.toSingleEquiv (show
      -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega)
      (singleProductCocycle P Q p q a f hf).1 =
    Cochain.toSingleEquiv (show
      -((p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ) = 0 by omega)
      (Cochain.toSingleMk
        ((P.cochainComplexXIso (-((p + q : ℕ) : ℤ)) (p + q) rfl).hom ≫
          projectiveProductComponent P Q p q a ≫ f) (by omega))
  rw [singleProductCocycle_component, Cochain.toSingleEquiv_toSingleMk]
  simp only [projectiveProductComponent, Category.assoc, Iso.hom_inv_id_assoc]

/-- Choosing another lift of the same Ext class gives the same component product in Ext. -/
theorem projectiveProduct_extMk_eq_of_reader_eq (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (a a' : Cocycle P.cochainComplex Q.cochainComplex (p : ℤ))
    (ha : projectiveYonedaReader P Q p (CohomologyClass.mk a) =
      projectiveYonedaReader P Q p (CohomologyClass.mk a'))
    (f : Q.complex.X q ⟶ Z) (hf : Q.complex.d (q + 1) q ≫ f = 0) :
    P.extMk (projectiveProductComponent P Q p q a ≫ f) (p + q + 1) rfl
        (projectiveProductComponent_cycle P Q p q a f hf) =
      P.extMk (projectiveProductComponent P Q p q a' ≫ f) (p + q + 1) rfl
        (projectiveProductComponent_cycle P Q p q a' f hf) := by
  rw [← projectiveYonedaReader_comp_extMk, ← projectiveYonedaReader_comp_extMk, ha]

end CategoryTheory.Abelian.Ext
