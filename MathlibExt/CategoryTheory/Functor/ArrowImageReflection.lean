/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Reflection of isomorphisms from an essential image of arrows

An essentially surjective functor on arrow categories supplies representatives of
every morphism, including its two endpoint isomorphisms. Reflection of isomorphisms
can therefore be checked on the original arrow images.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {E : Type uE} [Category.{vE} E]

/-- **Composition of arrow functors.**

For functors \(F:C\to D\), \(G:D\to E\), their induced arrow functors satisfy
\(G^\to\circ F^\to\simeq(G\circ F)^\to\). This comparison keeps the original
endpoint maps.

Source: derived here.
-/
def mapArrowCompIso (F : C ⥤ D) (G : D ⥤ E) :
    F.mapArrow ⋙ G.mapArrow ≅ (F ⋙ G).mapArrow :=
  Iso.refl _

/-- **Forward component of arrow composition.**

For an original arrow \(a:X\to Y\), the comparison has component
\((\mathrm{mapArrowCompIso}_{F,G})_a=1_{G(F(a))}\).

Source: derived here.
-/
@[simp]
theorem mapArrowCompIso_hom_app (F : C ⥤ D) (G : D ⥤ E) (a : Arrow C) :
    (mapArrowCompIso F G).hom.app a = 𝟙 _ :=
  rfl

/-- **Inverse component of arrow composition.**

For an original arrow \(a:X\to Y\), the inverse comparison has component
\((\mathrm{mapArrowCompIso}_{F,G})^{-1}_a=1_{G(F(a))}\).

Source: derived here.
-/
@[simp]
theorem mapArrowCompIso_inv_app (F : C ⥤ D) (G : D ⥤ E) (a : Arrow C) :
    (mapArrowCompIso F G).inv.app a = 𝟙 _ :=
  rfl

/-- **Reflection from representative arrows.**

Let \(Q:C\to D\) have essentially surjective \(Q^\to\), and let \(F:D\to E\).
If \(F(Q(a))\) being invertible implies that \(Q(a)\) is invertible for every
original arrow \(a\), then \(F\) reflects isomorphisms.

Source: derived here.
-/
theorem reflectsIsomorphisms_of_mapArrow_essSurj
    (Q : C ⥤ D) [Q.mapArrow.EssSurj] (F : D ⥤ E)
    (h : ∀ a : Arrow C, IsIso (F.map (Q.map a.hom)) → IsIso (Q.map a.hom)) :
    F.ReflectsIsomorphisms := by
  refine ⟨?_⟩
  intro X Y f hf
  let a := Q.mapArrow.objPreimage (Arrow.mk f)
  let e : Q.mapArrow.obj a ≅ Arrow.mk f :=
    Q.mapArrow.objObjPreimageIso (Arrow.mk f)
  let eF : Arrow.mk (F.map (Q.map a.hom)) ≅ Arrow.mk (F.map f) :=
    F.mapArrow.mapIso e
  have hF : IsIso (F.map (Q.map a.hom)) :=
    ((MorphismProperty.isomorphisms E).arrow_iso_iff eF).2 hf
  exact ((MorphismProperty.isomorphisms D).arrow_iso_iff e).1 (h a hF)

/-- **Criterion for reflection on arrow images.**

For \(Q:C\to D\) with essentially surjective \(Q^\to\), and \(F:D\to E\),
\[
F\text{ reflects isomorphisms}\iff
\forall a,\quad F(Q(a))\in\mathrm{Iso}\Rightarrow Q(a)\in\mathrm{Iso}.
\]

Source: derived here.
-/
theorem reflectsIsomorphisms_iff_mapArrow_essSurj
    (Q : C ⥤ D) [Q.mapArrow.EssSurj] (F : D ⥤ E) :
    F.ReflectsIsomorphisms ↔
      ∀ a : Arrow C, IsIso (F.map (Q.map a.hom)) → IsIso (Q.map a.hom) := by
  constructor
  · intro hF
    letI := hF
    intro a ha
    letI := ha
    exact isIso_of_reflects_iso (Q.map a.hom) F
  · exact reflectsIsomorphisms_of_mapArrow_essSurj Q F

end CategoryTheory.Functor
