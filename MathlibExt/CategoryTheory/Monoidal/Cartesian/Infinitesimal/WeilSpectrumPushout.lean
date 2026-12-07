/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Relative spectra of algebra pushouts

A point of the relative spectrum of an algebra pushout is the unique extension of two
algebra points that agree on the common algebra, when algebra carriers and site morphisms
are in the same universe. This extension is coherent under restriction of the parameter,
so the relative spectrum sends the pushout to a presheaf pullback.
If all four presheaves are represented, their representing objects form a pullback
with the induced spectrum maps as projections.
-/

@[expose] public noncomputable section

namespace CategoryTheory.WeilSpectrum

open Limits Opposite MonoidalCategory
open scoped RingObj CommRingObj

universe u v uk

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uk} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  {A B E : CommAlgCat.{v} k} {f : E ⟶ A} {g : E ⟶ B}

/-- Extend compatible points on the two algebras by the native algebra pushout property. -/
def pushoutPoint {c : PushoutCocone f g} (hc : IsColimit c) {T : C}
    (a : PointHom scalars (A : Type v) T) (b : PointHom scalars (B : Type v) T)
    (h : letI := PolynomialLocus.scalarAlgebra R scalars T; a.comp f.hom = b.comp g.hom) :
    PointHom scalars (c.pt : Type v) T := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact (PushoutCocone.IsColimit.desc hc (CommAlgCat.ofHom a) (CommAlgCat.ofHom b)
    (CommAlgCat.hom_ext h)).hom

/-- The extension restricts to the original point on the left algebra. -/
theorem pushoutPoint_inl {c : PushoutCocone f g} (hc : IsColimit c) {T : C}
    (a : PointHom scalars (A : Type v) T) (b : PointHom scalars (B : Type v) T)
    (h : letI := PolynomialLocus.scalarAlgebra R scalars T; a.comp f.hom = b.comp g.hom) :
    let := PolynomialLocus.scalarAlgebra R scalars T
    (pushoutPoint scalars hc a b h).comp c.inl.hom = a := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact congrArg CommAlgCat.Hom.hom
    (PushoutCocone.IsColimit.inl_desc hc (CommAlgCat.ofHom a) (CommAlgCat.ofHom b)
      (CommAlgCat.hom_ext h))

/-- The extension restricts to the original point on the right algebra. -/
theorem pushoutPoint_inr {c : PushoutCocone f g} (hc : IsColimit c) {T : C}
    (a : PointHom scalars (A : Type v) T) (b : PointHom scalars (B : Type v) T)
    (h : letI := PolynomialLocus.scalarAlgebra R scalars T; a.comp f.hom = b.comp g.hom) :
    let := PolynomialLocus.scalarAlgebra R scalars T
    (pushoutPoint scalars hc a b h).comp c.inr.hom = b := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact congrArg CommAlgCat.Hom.hom
    (PushoutCocone.IsColimit.inr_desc hc (CommAlgCat.ofHom a) (CommAlgCat.ofHom b)
      (CommAlgCat.hom_ext h))

/-- Two points of an algebra pushout agree if their restrictions to both algebras agree. -/
theorem pushoutPoints_ext {c : PushoutCocone f g} (hc : IsColimit c) {T : C}
    {p q : PointHom scalars (c.pt : Type v) T}
    (hl : letI := PolynomialLocus.scalarAlgebra R scalars T; p.comp c.inl.hom = q.comp c.inl.hom)
    (hr : letI := PolynomialLocus.scalarAlgebra R scalars T; p.comp c.inr.hom = q.comp c.inr.hom) :
    p = q := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  have e : CommAlgCat.ofHom p = CommAlgCat.ofHom q :=
    PushoutCocone.IsColimit.hom_ext hc (CommAlgCat.hom_ext hl) (CommAlgCat.hom_ext hr)
  exact congrArg CommAlgCat.Hom.hom e

local notation "Spec" => presheafFunctor scalars

/-- The cone obtained by applying the relative spectrum functor to an algebra pushout cocone.
Its two projections precompose the algebra points with the respective cocone maps. -/
@[implicit_reducible]
def pushoutPresheafCone (c : PushoutCocone f g) :
    PullbackCone ((Spec).map f.op) ((Spec).map g.op) :=
  PullbackCone.mk ((Spec).map c.inl.op) ((Spec).map c.inr.op) (by
    simp only [← Functor.map_comp, ← op_comp, c.condition])

/-- Evaluating a cone's compatibility on a section gives equality of the two algebra points
restricted to the common algebra. -/
theorem conePointCondition (s : PullbackCone ((Spec).map f.op) ((Spec).map g.op))
    (T : Cᵒᵖ) (x : s.pt.obj T) :
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    (s.fst.app T x).comp f.hom = (s.snd.app T x).comp g.hom :=
  congrArg (fun n ↦ n.app T x) s.condition

/-- The map from a compatible presheaf cone, obtained by extending its two points at each stage. -/
def pushoutPresheafLift {c : PushoutCocone f g} (hc : IsColimit c)
    (s : PullbackCone ((Spec).map f.op) ((Spec).map g.op)) : s.pt ⟶ (Spec).obj (op c.pt) where
  app T := ↾fun x ↦ pushoutPoint scalars hc (s.fst.app T x) (s.snd.app T x)
    (conePointCondition scalars s T x)
  naturality {X Y} q := by
    let := PolynomialLocus.scalarAlgebra R scalars X.unop
    let := PolynomialLocus.scalarAlgebra R scalars Y.unop
    apply ConcreteCategory.hom_ext
    intro x
    let y := s.pt.map q x
    let p := pushoutPoint scalars hc (s.fst.app X x) (s.snd.app X x)
      (conePointCondition scalars s X x)
    let p' := pushoutPoint scalars hc (s.fst.app Y y) (s.snd.app Y y)
      (conePointCondition scalars s Y y)
    let res := PolynomialLocus.scalarRestriction R scalars q.unop
    change p' = res.comp p
    apply pushoutPoints_ext scalars hc
    · exact (pushoutPoint_inl scalars hc (s.fst.app Y y) (s.snd.app Y y)
        (conePointCondition scalars s Y y)).trans
        ((ConcreteCategory.congr_hom (s.fst.naturality q) x).trans
          ((congrArg (fun a : PointHom scalars (A : Type v) X.unop ↦ res.comp a)
            (pushoutPoint_inl scalars hc (s.fst.app X x) (s.snd.app X x)
              (conePointCondition scalars s X x))).symm.trans
            (AlgHom.comp_assoc res p c.inl.hom).symm))
    · exact (pushoutPoint_inr scalars hc (s.fst.app Y y) (s.snd.app Y y)
        (conePointCondition scalars s Y y)).trans
        ((ConcreteCategory.congr_hom (s.snd.naturality q) x).trans
          ((congrArg (fun b : PointHom scalars (B : Type v) X.unop ↦ res.comp b)
            (pushoutPoint_inr scalars hc (s.fst.app X x) (s.snd.app X x)
              (conePointCondition scalars s X x))).symm.trans
            (AlgHom.comp_assoc res p c.inr.hom).symm))

/-- The image of a colimiting algebra pushout cocone is a limiting presheaf pullback cone. -/
def pushoutPresheafIsLimit {c : PushoutCocone f g} (hc : IsColimit c) :
    IsLimit (pushoutPresheafCone scalars c) := by
  refine PullbackCone.isLimitAux' _ fun s ↦ ⟨pushoutPresheafLift scalars hc s, ?_, ?_, ?_⟩
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    exact pushoutPoint_inl scalars hc (s.fst.app T x) (s.snd.app T x)
      (conePointCondition scalars s T x)
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    exact pushoutPoint_inr scalars hc (s.fst.app T x) (s.snd.app T x)
      (conePointCondition scalars s T x)
  · intro m hl hr
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    apply pushoutPoints_ext scalars hc
    · exact (congrArg (fun n ↦ n.app T x) hl).trans
        (pushoutPoint_inl scalars hc (s.fst.app T x) (s.snd.app T x)
          (conePointCondition scalars s T x)).symm
    · exact (congrArg (fun n ↦ n.app T x) hr).trans
        (pushoutPoint_inr scalars hc (s.fst.app T x) (s.snd.app T x)
          (conePointCondition scalars s T x)).symm

/-- The native lift of a compatible presheaf cone evaluates to the algebra pushout lift. -/
theorem pushoutPresheafIsLimit_lift_app {c : PushoutCocone f g} (hc : IsColimit c)
    (s : PullbackCone ((Spec).map f.op) ((Spec).map g.op)) (T : Cᵒᵖ) (x : s.pt.obj T) :
    ((pushoutPresheafIsLimit scalars hc).lift s).app T x =
      pushoutPoint scalars hc (s.fst.app T x) (s.snd.app T x) (conePointCondition scalars s T x) :=
  rfl

section Represented

variable {c : PushoutCocone f g} {U X Y Z : C}
  (eE : (presheaf scalars (E : Type v)).RepresentableBy U)
  (eA : (presheaf scalars (A : Type v)).RepresentableBy X)
  (eB : (presheaf scalars (B : Type v)).RepresentableBy Y)
  (eP : (presheaf scalars (c.pt : Type v)).RepresentableBy Z)

/-- The represented cone on the maps of the two algebras out of the common algebra,
with the two spectrum maps induced by the pushout inclusions as projections. -/
@[implicit_reducible]
def pushoutRepresentingCone : PullbackCone (map eA eE f.hom) (map eB eE g.hom) :=
  PullbackCone.mk (map eP eA c.inl.hom) (map eP eB c.inr.hom) (by
    rw [map_comp, map_comp]
    exact congrArg (map eP eE) (congrArg CommAlgCat.Hom.hom c.condition))

/-- The given representations of a pushout diagram themselves form a pullback cone,
without assuming that the ambient category has pullbacks. -/
def pushoutRepresentingIsLimit (hc : IsColimit c) :
    IsLimit (pushoutRepresentingCone scalars eE eA eB eP) := by
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  let := PolynomialLocus.scalarAlgebra R scalars s.pt
  have h : (eA.homEquiv s.fst).comp f.hom = (eB.homEquiv s.snd).comp g.hom :=
    (homEquiv_comp_map eA eE f.hom s.fst).symm.trans
      ((congrArg eE.homEquiv s.condition).trans (homEquiv_comp_map eB eE g.hom s.snd))
  let p := pushoutPoint scalars hc (eA.homEquiv s.fst) (eB.homEquiv s.snd) h
  refine ⟨eP.homEquiv.symm p, ?_, ?_, ?_⟩
  · apply eA.homEquiv.injective
    change eA.homEquiv (eP.homEquiv.symm p ≫ map eP eA c.inl.hom) = _
    rw [homEquiv_comp_map, Equiv.apply_symm_apply]
    exact pushoutPoint_inl scalars hc (eA.homEquiv s.fst) (eB.homEquiv s.snd) h
  · apply eB.homEquiv.injective
    change eB.homEquiv (eP.homEquiv.symm p ≫ map eP eB c.inr.hom) = _
    rw [homEquiv_comp_map, Equiv.apply_symm_apply]
    exact pushoutPoint_inr scalars hc (eA.homEquiv s.fst) (eB.homEquiv s.snd) h
  · intro m hl hr
    change m ≫ map eP eA c.inl.hom = s.fst at hl
    change m ≫ map eP eB c.inr.hom = s.snd at hr
    apply eP.homEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply pushoutPoints_ext scalars hc
    · rw [← homEquiv_comp_map eP eA, hl]
      exact (pushoutPoint_inl scalars hc (eA.homEquiv s.fst) (eB.homEquiv s.snd) h).symm
    · rw [← homEquiv_comp_map eP eB, hr]
      exact (pushoutPoint_inr scalars hc (eA.homEquiv s.fst) (eB.homEquiv s.snd) h).symm

end Represented

end CategoryTheory.WeilSpectrum
