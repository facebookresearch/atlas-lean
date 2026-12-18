/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.FilteredModuleQuotientDiagrams

/-!
# Coefficients in actual nested-submodule quotient diagrams

An arbitrary natural transformation of module-valued diagrams preserving
both submodule families induces a natural transformation of their native
kernel short exact rows. The induced transformation respects coefficient
identities and composition. No coefficient isomorphism or expected quotient
square is required.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v uC vC

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] {C : Type uC} [Category.{vC} C]
  (A B D : C ⥤ ModuleCat.{v} R)
  (P Q : ∀ X : C, Submodule R (A.obj X)) (h : ∀ X, P X ≤ Q X)
  (hP : ∀ {X Y : C} (f : X ⟶ Y), P X ≤ (P Y).comap (A.map f).hom)
  (hQ : ∀ {X Y : C} (f : X ⟶ Y), Q X ≤ (Q Y).comap (A.map f).hom)
  (P' Q' : ∀ X : C, Submodule R (B.obj X)) (h' : ∀ X, P' X ≤ Q' X)
  (hP' : ∀ {X Y : C} (f : X ⟶ Y), P' X ≤ (P' Y).comap (B.map f).hom)
  (hQ' : ∀ {X Y : C} (f : X ⟶ Y), Q' X ≤ (Q' Y).comap (B.map f).hom)
  (P'' Q'' : ∀ X : C, Submodule R (D.obj X)) (h'' : ∀ X, P'' X ≤ Q'' X)
  (hP'' : ∀ {X Y : C} (f : X ⟶ Y), P'' X ≤ (P'' Y).comap (D.map f).hom)
  (hQ'' : ∀ {X Y : C} (f : X ⟶ Y), Q'' X ≤ (Q'' Y).comap (D.map f).hom)

/-- **A filtration-preserving natural transformation induces actual factor-row coefficients.**
The only extra conditions are containments for its original module maps.
Naturality is derived from the original natural transformation square.

Source: derived here.
-/
def submoduleFactorCoefficientNatTrans (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) :
    submoduleFactorRowFunctor A P Q h hP hQ ⟶
      submoduleFactorRowFunctor B P' Q' h' hP' hQ' where
  app X := submoduleFactorRowMap (h X) (h' X) (α.app X).hom (αP X) (αQ X)
  naturality {X Y} f := by
    have he : (α.app Y).hom.comp (A.map f).hom =
        (B.map f).hom.comp (α.app X).hom :=
      congrArg ModuleCat.Hom.hom (α.naturality f)
    exact submoduleFactorRowMap_square (h X) (h Y) (h' X) (h' Y)
      (A.map f).hom (B.map f).hom (α.app X).hom (α.app Y).hom
      (hP f) (hQ f) (hP' f) (hQ' f) (αP X) (αQ X) (αP Y) (αQ Y) he

/-- **The middle coefficient component sends `[m]` to the original `[α(m)]`.**
The equation applies even when the coefficient natural transformation is
neither a mono, an epi nor an isomorphism.

Source: derived here.
-/
theorem submoduleFactorCoefficientNatTrans_middle (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) (X : C) (m : A.obj X) :
    ((submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
      α αP αQ).app X).τ₂ ((P X).mkQ m) = (P' X).mkQ (α.app X m) :=
  rfl

/-- **The final coefficient component is the same original map modulo `Q`.**
Both quotient endpoints remain tied to the original coefficient.

Source: derived here.
-/
theorem submoduleFactorCoefficientNatTrans_final (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) (X : C) (m : A.obj X) :
    ((submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
      α αP αQ).app X).τ₃ ((Q X).mkQ m) = (Q' X).mkQ (α.app X m) :=
  rfl

/-- **The actual row coefficient transformation respects the original identity.**
Function extensionality supplies the component argument required by native
`NatTrans.ext`; the row identity law proves the component equality.

Source: derived here.
-/
theorem submoduleFactorCoefficientNatTrans_id :
    submoduleFactorCoefficientNatTrans A A P Q h hP hQ P Q h hP hQ
      (𝟙 A) (fun _ _ hm => hm) (fun _ _ hm => hm) =
      𝟙 (submoduleFactorRowFunctor A P Q h hP hQ) := by
  apply NatTrans.ext
  funext X
  exact submoduleFactorRowMap_id (h X)

/-- **The actual row coefficient transformation respects vertical composition.**
The source containments compose on original elements. Its three quotient
and kernel components obey the proved row composition law.

Source: derived here.
-/
theorem submoduleFactorCoefficientNatTrans_comp (α : A ⟶ B) (β : B ⟶ D)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom)
    (βP : ∀ X, P' X ≤ (P'' X).comap (β.app X).hom)
    (βQ : ∀ X, Q' X ≤ (Q'' X).comap (β.app X).hom) :
    submoduleFactorCoefficientNatTrans A D P Q h hP hQ P'' Q'' h'' hP'' hQ''
        (α ≫ β) (fun _ _ hm => βP _ (αP _ hm)) (fun _ _ hm => βQ _ (αQ _ hm)) =
      submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ' α αP αQ ≫
        submoduleFactorCoefficientNatTrans B D P' Q' h' hP' hQ' P'' Q'' h'' hP'' hQ''
          β βP βQ := by
  apply NatTrans.ext
  funext X
  exact submoduleFactorRowMap_comp (h X) (h' X) (h'' X)
    (α.app X).hom (β.app X).hom (αP X) (αQ X) (βP X) (βQ X)

/-- **The earned relative/kernel diagram isomorphism commutes with original coefficients.**
The statement is a component square between concrete relative row maps and
the native kernel-row coefficient maps, with no chosen-section naturality.

Source: derived here.
-/
theorem relativeSubmoduleRowFunctorIso_coefficient (α : A ⟶ B)
    (αP : ∀ X, P X ≤ (P' X).comap (α.app X).hom)
    (αQ : ∀ X, Q X ≤ (Q' X).comap (α.app X).hom) (X : C) :
    relativeSubmoduleRowMap (h X) (h' X) (α.app X).hom (αP X) (αQ X) ≫
        (relativeSubmoduleRowFunctorIso B P' Q' h' hP' hQ').hom.app X =
      (relativeSubmoduleRowFunctorIso A P Q h hP hQ).hom.app X ≫
        (submoduleFactorCoefficientNatTrans A B P Q h hP hQ P' Q' h' hP' hQ'
          α αP αQ).app X :=
  relativeSubmoduleRowIso_naturality (h X) (h' X) (α.app X).hom (αP X) (αQ X)

end CategoryTheory.ShortComplex
