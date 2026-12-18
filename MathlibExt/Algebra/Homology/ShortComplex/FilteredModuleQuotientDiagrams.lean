/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequenceNaturality

/-!
# Nested-submodule quotient sequences in arbitrary diagrams

A module-valued functor and two stable submodule families `P ≤ Q` give a
functor of native short exact quotient-factor rows. The concrete relative
rows form a second functor, naturally isomorphic to the first. The indexing
category is arbitrary and has an independent object and morphism universe;
no additive structure on the indexing category is needed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v uC vC

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] {C : Type uC} [Category.{vC} C]
  (A : C ⥤ ModuleCat.{v} R)
  (P Q : ∀ X : C, Submodule R (A.obj X)) (h : ∀ X, P X ≤ Q X)
  (hP : ∀ {X Y : C} (f : X ⟶ Y), P X ≤ (P Y).comap (A.map f).hom)
  (hQ : ∀ {X Y : C} (f : X ⟶ Y), Q X ≤ (Q Y).comap (A.map f).hom)

/-- **Stable nested submodules give a functor of the actual native kernel rows.**
The source maps are the original functor maps on the quotients and their
native kernel restrictions. Identity and composition are proved row laws.

Source: derived here.
-/
def submoduleFactorRowFunctor : C ⥤ ShortComplex (ModuleCat.{v} R) where
  obj X := submoduleFactorRow (h X)
  map f := submoduleFactorRowMap (h _) (h _) (A.map f).hom (hP f) (hQ f)
  map_id X := by
    have he : (A.map (𝟙 X)).hom = LinearMap.id := by
      rw [A.map_id]
      rfl
    dsimp only
    rw [he]
    exact submoduleFactorRowMap_id (h X)
  map_comp f g := by
    have he : (A.map (f ≫ g)).hom = (A.map g).hom.comp (A.map f).hom := by
      rw [A.map_comp]
      rfl
    dsimp only
    rw [he]
    exact submoduleFactorRowMap_comp (h _) (h _) (h _)
      (A.map f).hom (A.map g).hom (hP f) (hQ f) (hP g) (hQ g)

/-- **Every row of the arbitrary diagram is short exact from the filtration data.**
No expected diagram exactness, finite-limit preservation or source-shape
assumption occurs in the hypotheses.

Source: derived here.
-/
theorem submoduleFactorRowFunctor_shortExact (X : C) :
    ((submoduleFactorRowFunctor A P Q h hP hQ).obj X).ShortExact :=
  submoduleFactorRow_shortExact (h X)

/-- **The middle source component is the original quotient map on `A.map f`.**
This characteristic equation permits clients to use native quotient
representatives without unpacking a chosen diagram model.

Source: derived here.
-/
theorem submoduleFactorRowFunctor_map_middle {X Y : C} (f : X ⟶ Y) (m : A.obj X) :
    ((submoduleFactorRowFunctor A P Q h hP hQ).map f).τ₂ ((P X).mkQ m) =
      (P Y).mkQ (A.map f m) :=
  rfl

/-- **The final source component is the original quotient map modulo `Q`.**
The same source morphism controls both quotient endpoints.

Source: derived here.
-/
theorem submoduleFactorRowFunctor_map_final {X Y : C} (f : X ⟶ Y) (m : A.obj X) :
    ((submoduleFactorRowFunctor A P Q h hP hQ).map f).τ₃ ((Q X).mkQ m) =
      (Q Y).mkQ (A.map f m) :=
  rfl

/-- **The concrete relative quotients also form an actual row functor.**
The first source map is the native relative quotient of the restricted
ambient map. Its identity and composition were earned on representatives.

Source: derived here.
-/
def relativeSubmoduleRowFunctor : C ⥤ ShortComplex (ModuleCat.{v} R) where
  obj X := relativeSubmoduleRow (h X)
  map f := relativeSubmoduleRowMap (h _) (h _) (A.map f).hom (hP f) (hQ f)
  map_id X := by
    have he : (A.map (𝟙 X)).hom = LinearMap.id := by
      rw [A.map_id]
      rfl
    dsimp only
    rw [he]
    exact relativeSubmoduleRowMap_id (h X)
  map_comp f g := by
    have he : (A.map (f ≫ g)).hom = (A.map g).hom.comp (A.map f).hom := by
      rw [A.map_comp]
      rfl
    dsimp only
    rw [he]
    exact relativeSubmoduleRowMap_comp (h _) (h _) (h _)
      (A.map f).hom (A.map g).hom (hP f) (hQ f) (hP g) (hQ g)

/-- **The concrete relative diagram is pointwise short exact.**
The conclusion is an earned property of the original nested-submodule row.

Source: derived here.
-/
theorem relativeSubmoduleRowFunctor_shortExact (X : C) :
    ((relativeSubmoduleRowFunctor A P Q h hP hQ).obj X).ShortExact :=
  relativeSubmoduleRow_shortExact (h X)

/-- **The concrete relative diagram is naturally isomorphic to the native kernel diagram.**
The first component is the earned relative-kernel equivalence; the middle
and final components are identities on the original quotient objects.

Source: derived here.
-/
def relativeSubmoduleRowFunctorIso :
    relativeSubmoduleRowFunctor A P Q h hP hQ ≅
      submoduleFactorRowFunctor A P Q h hP hQ :=
  NatIso.ofComponents (fun X => relativeSubmoduleRowIso (h X)) (fun f =>
    relativeSubmoduleRowIso_naturality (h _) (h _) (A.map f).hom (hP f) (hQ f))

end CategoryTheory.ShortComplex
