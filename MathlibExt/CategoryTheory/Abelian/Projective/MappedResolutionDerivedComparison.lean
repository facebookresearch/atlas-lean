/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.Projective.MiddleFunctorTransport
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Derived comparison through a mapped projective resolution

An additive functor H preserving projective objects and homology maps a projective
resolution P of X to a projective resolution of H(X). For an additive functor G, these
resolutions compare the left derived functors of H ⋙ G with those of G at H(X).
The comparison is natural in morphisms of projective resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasProjectiveResolutions D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : C ⥤ D) [H.Additive] [H.PreservesProjectiveObjects] [H.PreservesHomology]
  (G : D ⥤ E) [G.Additive]

/-- P and its image under H compare the derived functors of H ⋙ G and G. -/
def mappedResolutionLeftDerivedComparison {X : C} (P : ProjectiveResolution X) (n : ℕ) :
    ((H ⋙ G).leftDerived n).obj X ≅ (G.leftDerived n).obj (H.obj X) :=
  P.isoLeftDerivedObj (H ⋙ G) n ≪≫
    (homologyFunctor E (ComplexShape.down ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (F := H) (G := G)
        (Iso.refl (H ⋙ G)) (ComplexShape.down ℕ)).symm.app P.complex) ≪≫
    ((H.mapProjectiveResolution P).isoLeftDerivedObj G n).symm

/-- The derived comparison commutes with every compatible morphism of resolutions. -/
@[reassoc]
theorem mappedResolutionLeftDerivedComparison_naturality
    {X Y : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
    {a : X ⟶ Y} (r : ProjectiveResolution.Hom P Q a) (n : ℕ) :
    ((H ⋙ G).leftDerived n).map a ≫ (mappedResolutionLeftDerivedComparison H G Q n).hom =
      (mappedResolutionLeftDerivedComparison H G P n).hom ≫
        (G.leftDerived n).map (H.map a) := by
  let rH := H.mapProjectiveResolutionHom r
  let A := homologyFunctor E (ComplexShape.down ℕ) n
  let χ := Functor.mapHomologicalComplexCompIso (F := H) (G := G)
    (Iso.refl (H ⋙ G)) (ComplexShape.down ℕ)
  have hr : r.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ a := by
    simpa only [ChainComplex.single₀_map_f_zero] using r.hom_f_zero_comp_π_f_zero
  have hrH : rH.hom.f 0 ≫ (H.mapProjectiveResolution Q).π.f 0 =
      (H.mapProjectiveResolution P).π.f 0 ≫ H.map a := by
    simpa only [ChainComplex.single₀_map_f_zero] using rH.hom_f_zero_comp_π_f_zero
  have h₁ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality a P Q r.hom hr (H ⋙ G) n
  have h₂ : A.map (((H ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map r.hom) ≫
      A.map (χ.inv.app Q.complex) = A.map (χ.inv.app P.complex) ≫
        A.map ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map rH.hom) :=
    (isoWhiskerRight χ.symm A).hom.naturality r.hom
  have h₃ := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (H.map a)
    (H.mapProjectiveResolution P) (H.mapProjectiveResolution Q) rH.hom hrH G n
  let s₁ : CommSq (P.isoLeftDerivedObj (H ⋙ G) n).hom
      (((H ⋙ G).leftDerived n).map a)
      (A.map (((H ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map r.hom))
      (Q.isoLeftDerivedObj (H ⋙ G) n).hom := ⟨h₁.symm⟩
  let s₂ : CommSq (A.map (χ.inv.app P.complex))
      (A.map (((H ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map r.hom))
      (A.map ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map rH.hom))
      (A.map (χ.inv.app Q.complex)) := ⟨h₂.symm⟩
  let s₃ : CommSq ((H.mapProjectiveResolution P).isoLeftDerivedObj G n).inv
      (A.map ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map rH.hom))
      ((G.leftDerived n).map (H.map a))
      ((H.mapProjectiveResolution Q).isoLeftDerivedObj G n).inv := ⟨h₃⟩
  change ((H ⋙ G).leftDerived n).map a ≫
      ((Q.isoLeftDerivedObj (H ⋙ G) n).hom ≫ A.map (χ.inv.app Q.complex) ≫
        ((H.mapProjectiveResolution Q).isoLeftDerivedObj G n).inv) =
    ((P.isoLeftDerivedObj (H ⋙ G) n).hom ≫ A.map (χ.inv.app P.complex) ≫
      ((H.mapProjectiveResolution P).isoLeftDerivedObj G n).inv) ≫
        (G.leftDerived n).map (H.map a)
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

end CategoryTheory.ProjectiveResolution
