/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectivePresentationDeltaKernel

/-!
# A projective presentation read through any supplied projective resolution

The intrinsic first-derived kernel identification is computed by the
native resolution equivalence on every supplied projective resolution.
Actual compatible complex maps intertwine this reader, independently of
their lift choice. Identity, composition and coefficient maps retain the
same original connecting normalization.

The actual mapped homology of every resolution vanishes above degree one
for a projective presentation. These results require only an additive
functor and the two projective presentation terms; they introduce no
projective-resolution, derived-functor or output-isomorphism factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The existing native homology object of a mapped supplied projective resolution. -/
abbrev resolutionHomology {X : C} (P : ProjectiveResolution X) (n : ℕ) : D :=
  ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n

/-- The actual native homology map of a supplied complex comparison. -/
abbrev resolutionHomologyMap {X Y : C} (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (φ : P.complex ⟶ Q.complex) (n : ℕ) :
    resolutionHomology F P n ⟶ resolutionHomology F Q n :=
  (F.mapHomologicalComplex (.down ℕ) ⋙ HomologicalComplex.homologyFunctor D (.down ℕ) n).map φ

/-- The original connecting-normalized first-derived kernel reader for any supplied resolution. -/
def chosenProjectivePresentationKernelIso (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] (P : ProjectiveResolution S.X₃) :
    resolutionHomology F P 1 ≅ kernel (F.map S.f) :=
  (P.isoLeftDerivedObj F 1).symm ≪≫ projectivePresentationFirstDerivedKernelIso F S hS

/-- The reader keeps the actual native connecting map into the original first presentation term. -/
@[reassoc]
theorem chosenProjectivePresentationKernelIso_hom_ι (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] (P : ProjectiveResolution S.X₃) :
    (chosenProjectivePresentationKernelIso F S hS P).hom ≫ kernel.ι (F.map S.f) =
      (P.isoLeftDerivedObj F 1).inv ≫ projectivePresentationDelta F S hS := by
  simp only [chosenProjectivePresentationKernelIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, projectivePresentationFirstDerivedKernelIso_hom_ι]

/-- Actual comparison maps intertwine the original first-term kernel map. -/
@[reassoc]
theorem chosenProjectivePresentationKernelIso_naturality
    (S T : ShortComplex C) (hS : S.ShortExact) (hT : T.ShortExact)
    [Projective S.X₁] [Projective S.X₂] [Projective T.X₁] [Projective T.X₂]
    (ψ : S ⟶ T) (P : ProjectiveResolution S.X₃) (Q : ProjectiveResolution T.X₃)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ ψ.τ₃) :
    resolutionHomologyMap F P Q φ 1 ≫ (chosenProjectivePresentationKernelIso F T hT Q).hom =
      (chosenProjectivePresentationKernelIso F S hS P).hom ≫
        kernel.map (F.map S.f) (F.map T.f) (F.map ψ.τ₁) (F.map ψ.τ₂)
          (by rw [← F.map_comp, ← ψ.comm₁₂, F.map_comp]) := by
  simp only [chosenProjectivePresentationKernelIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, resolutionHomologyMap, Functor.comp_map]
  rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality_assoc ψ.τ₃ P Q φ comm F 1,
    projectivePresentationFirstDerivedKernelIso_naturality]

/-- Any two compatible resolution lifts give the same actual mapped homology map in every degree. -/
theorem resolutionHomologyMap_eq_of_same_lift {X Y : C} (f : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ ψ : P.complex ⟶ Q.complex)
    (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f)
    (hψ : ψ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) :
    resolutionHomologyMap F P Q φ n = resolutionHomologyMap F P Q ψ n := by
  apply (cancel_mono (Q.isoLeftDerivedObj F n).inv).1
  rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ hφ F n,
    ← ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q ψ hψ F n]

/-- Every compatible lift of the identity acts as identity on the actual mapped homology. -/
theorem resolutionHomologyMap_identity {X : C} (P : ProjectiveResolution X)
    (φ : P.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = P.π.f 0) (n : ℕ) :
    resolutionHomologyMap F P P φ n = 𝟙 _ := by
  apply (cancel_mono (P.isoLeftDerivedObj F n).inv).1
  rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 X) P P φ
    (by exact hφ.trans (Category.comp_id (P.π.f 0)).symm) F n]
  simp only [Functor.map_id, Category.comp_id, Category.id_comp]

/-- Actual compatible identity comparisons are isomorphisms in every mapped homology degree. -/
theorem resolutionHomologyMap_identity_isIso {X : C} (P Q : ProjectiveResolution X)
    (φ : P.complex ⟶ Q.complex) (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    IsIso (resolutionHomologyMap F P Q φ n) := by
  have he : resolutionHomologyMap F P Q φ n =
      (P.isoLeftDerivedObj F n).inv ≫ (Q.isoLeftDerivedObj F n).hom := by
    apply (cancel_mono (Q.isoLeftDerivedObj F n).inv).1
    rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 X) P Q φ
      (by exact hφ.trans (Category.comp_id (P.π.f 0)).symm) F n]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.map_id]
  rw [he]
  infer_instance

/-- Actual successive mapped homology maps agree with any compatible lift of the composite. -/
theorem resolutionHomologyMap_composition {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (T : ProjectiveResolution Z)
    (φ : P.complex ⟶ Q.complex) (ψ : Q.complex ⟶ T.complex) (θ : P.complex ⟶ T.complex)
    (hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f)
    (hψ : ψ.f 0 ≫ T.π.f 0 = Q.π.f 0 ≫ g)
    (hθ : θ.f 0 ≫ T.π.f 0 = P.π.f 0 ≫ (f ≫ g)) (n : ℕ) :
    resolutionHomologyMap F P Q φ n ≫ resolutionHomologyMap F Q T ψ n =
      resolutionHomologyMap F P T θ n := by
  rw [← Functor.map_comp]
  apply resolutionHomologyMap_eq_of_same_lift F (f ≫ g) P T (φ ≫ ψ) θ
  · change (φ.f 0 ≫ ψ.f 0) ≫ T.π.f 0 = P.π.f 0 ≫ (f ≫ g)
    have hleft : φ.f 0 ≫ (ψ.f 0 ≫ T.π.f 0) = φ.f 0 ≫ (Q.π.f 0 ≫ g) :=
      congrArg (fun k : Q.complex.X 0 ⟶ Z => φ.f 0 ≫ k) hψ
    have hright : φ.f 0 ≫ (Q.π.f 0 ≫ g) = P.π.f 0 ≫ (f ≫ g) := by
      calc
        _ = (φ.f 0 ≫ Q.π.f 0) ≫ g := (Category.assoc _ _ _).symm
        _ = (P.π.f 0 ≫ f) ≫ g :=
          congrArg (fun k : P.complex.X 0 ⟶ Y => k ≫ g) hφ
        _ = _ := Category.assoc _ _ _
    simpa only [Category.assoc] using hleft.trans hright
  · exact hθ

/-- The actual mapped homology of any resolution vanishes above degree one. -/
theorem isZero_resolutionHomology_projectivePresentation (S : ShortComplex C)
    (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
    (P : ProjectiveResolution S.X₃) (n : ℕ) : IsZero (resolutionHomology F P (n + 2)) :=
  (isZero_leftDerived_projectivePresentation_succ_succ F S hS n).of_iso
    (P.isoLeftDerivedObj F (n + 2)).symm

/-- The actual mapped complex is exact in each degree above the original presentation length. -/
theorem exactAt_resolution_projectivePresentation (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] (P : ProjectiveResolution S.X₃) (n : ℕ) :
    ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).ExactAt (n + 2) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (isZero_resolutionHomology_projectivePresentation F S hS P n)

section Coefficient

variable {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- Native coefficient maps on a supplied resolution keep the same original kernel reader. -/
@[reassoc]
theorem chosenProjectivePresentationKernelIso_coefficient (S : ShortComplex C)
    (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] (P : ProjectiveResolution S.X₃) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex α (.down ℕ)).app P.complex) 1 ≫
        (chosenProjectivePresentationKernelIso G S hS P).hom =
      (chosenProjectivePresentationKernelIso F S hS P).hom ≫
        kernel.map (F.map S.f) (G.map S.f) (α.app S.X₁) (α.app S.X₂) (α.naturality S.f) := by
  have h := P.leftDerived_app_eq α 1
  have hc := congrArg (fun t => (P.isoLeftDerivedObj F 1).inv ≫ t) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hc
  simp only [chosenProjectivePresentationKernelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc,
    show HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (.down ℕ)).app P.complex) 1 ≫
        (P.isoLeftDerivedObj G 1).inv =
      (P.isoLeftDerivedObj F 1).inv ≫ (α.leftDerived 1).app S.X₃ from hc.symm]
  simp only [Category.assoc, projectivePresentationFirstDerivedKernelIso_coefficient]

end Coefficient

end CategoryTheory.LeftDerivedDelta
