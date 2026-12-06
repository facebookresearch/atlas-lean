/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic

/-!
# Consumers of relative spectrum representations

The tests check scalar constants and restriction, contravariance in the algebra, the universal
property of the induced maps of representing objects, and augmentation points. In characteristic
two the image of `ε` can be nonzero and vary with the parameter, whereas the augmentation point
has zero coordinate at every parameter.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumTest

open WeilSpectrum

universe u v uₖ w w' w''

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  {A : Type w} [CommRing A] [Algebra k A] {B : Type w'} [CommRing B] [Algebra k B]
  {E : Type w''} [CommRing E] [Algebra k E] {X Y Z S T : C}

example (q : S ⟶ T) (r : k) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    letI := PolynomialLocus.scalarAlgebra R scalars S
    PolynomialLocus.scalarRestriction R scalars q (algebraMap k (T ⟶ R) r) =
      toUnit S ≫ scalars r := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  let := PolynomialLocus.scalarAlgebra R scalars S
  rw [(PolynomialLocus.scalarRestriction R scalars q).commutes,
    PolynomialLocus.scalarAlgebra_algebraMap]

example (q : S ⟶ T) (g : PointHom scalars A T) (a : A) :
    ((presheaf scalars A).map q.op g : PointHom scalars A S) a = q ≫ g a :=
  presheaf_map_apply scalars q g a

example (g : PointHom scalars A T) : g 1 = 1 := map_one g

example {U V : CommAlgCat.{w} k} (f : U ⟶ V) (q : S ⟶ T)
    (g : PointHom scalars (V : Type w) T) (a : U) :
    ((presheaf scalars (U : Type w)).map q.op
      (((presheafFunctor scalars).map f.op).app (op T) g) :
        PointHom scalars (U : Type w) S) a = q ≫ g (f.hom a) := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  let point : PointHom scalars (U : Type w) T :=
    ((presheafFunctor scalars).map f.op).app (op T) g
  have hpoint : point = g.comp f.hom := presheafFunctor_map_app scalars f T g
  exact (presheaf_map_apply scalars q point a).trans
    (congrArg (fun x : PointHom scalars (U : Type w) T ↦ q ≫ x a) hpoint)

example {U V : CommAlgCat.{w} k} (i : U ≅ V) (g : PointHom scalars (V : Type w) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (((presheafFunctor scalars).mapIso i.op).hom.app (op T) g :
      PointHom scalars (U : Type w) T) = g.comp i.hom.hom :=
  presheafFunctor_map_app scalars i.hom T g

example {U V : CommAlgCat.{w} k} (i : U ≅ V) (g : PointHom scalars (U : Type w) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (((presheafFunctor scalars).mapIso i.op).inv.app (op T) g :
      PointHom scalars (V : Type w) T) = g.comp i.inv.hom :=
  presheafFunctor_map_app scalars i.inv T g

variable (eB : (presheaf scalars B).RepresentableBy X)
  (eA : (presheaf scalars A).RepresentableBy Y) (eE : (presheaf scalars E).RepresentableBy Z)

example (q : S ⟶ T) (x : T ⟶ X) (f : A →ₐ[k] B) (a : A) :
    (eA.homEquiv (q ≫ x ≫ map eB eA f) : PointHom scalars A S) a =
      q ≫ (eB.homEquiv x : PointHom scalars B T) (f a) := by
  rw [eA.homEquiv_comp, presheaf_map_apply, homEquiv_comp_map]
  rfl

example (f : A →ₐ[k] B) (h : X ⟶ Y)
    (hh :
      letI := PolynomialLocus.scalarAlgebra R scalars X
      eA.homEquiv h = (eB.homEquiv (𝟙 X)).comp f) : h = map eB eA f :=
  (eq_map_iff eB eA f h).2 hh

example : map eA eA (AlgHom.id k A) = 𝟙 Y := map_id eA

example (f : A →ₐ[k] B) (g : E →ₐ[k] A) :
    map eB eA f ≫ map eA eE g = map eB eE (f.comp g) := map_comp eB eA eE f g

example (eA' : (presheaf scalars A).RepresentableBy X) (x : T ⟶ X) (y : T ⟶ Y) :
    eA.homEquiv (x ≫ (eA'.uniqueUpToIso eA).hom) = eA'.homEquiv x ∧
      eA'.homEquiv (y ≫ (eA'.uniqueUpToIso eA).inv) = eA.homEquiv y :=
  ⟨homEquiv_comp_uniqueUpToIso eA' eA x, homEquiv_comp_uniqueUpToIso_inv eA' eA y⟩

example (eA' : (presheaf scalars A).RepresentableBy X) (a : A →ₐ[k] k) :
    basepoint eA' a ≫ (eA'.uniqueUpToIso eA).hom = basepoint eA a :=
  basepoint_comp_uniqueUpToIso eA' eA a

example (f : A →ₐ[k] B) (b : B →ₐ[k] k) :
    basepoint eB b ≫ map eB eA f = basepoint eA (b.comp f) :=
  basepoint_comp_map eB eA f _ b rfl

example (a : A →ₐ[k] k) (z : A) :
    (eA.homEquiv (toUnit T ≫ basepoint eA a) : PointHom scalars A T) z =
      toUnit T ≫ scalars (a z) := by
  rw [homEquiv_basepoint]
  rfl

example (e : (presheaf scalars k).RepresentableBy X) :
    (isoUnit e).hom ≫ (isoUnit e).inv = 𝟙 X ∧ (isoUnit e).hom = toUnit X :=
  ⟨(isoUnit e).hom_inv_id, toUnit_unique _ _⟩

end Abstract

section CharacteristicTwo

attribute [local instance] PointwiseRingTest.typeCommRingObj

/-- Over `𝔽₂`, the coefficient inclusion into the constant generalized elements of `𝔽₂[ε]`. -/
private def charTwoScalars : ZMod 2 →+* (𝟙_ (Type 0) ⟶ DualNumber (ZMod 2)) where
  toFun a := ↾fun _ ↦ algebraMap (ZMod 2) (DualNumber (ZMod 2)) a
  map_zero' := by
    apply ConcreteCategory.hom_ext
    intro p
    exact map_zero (algebraMap (ZMod 2) (DualNumber (ZMod 2)))
  map_one' := by
    apply ConcreteCategory.hom_ext
    intro p
    exact map_one (algebraMap (ZMod 2) (DualNumber (ZMod 2)))
  map_add' a b := by
    apply ConcreteCategory.hom_ext
    intro p
    exact map_add (algebraMap (ZMod 2) (DualNumber (ZMod 2))) a b
  map_mul' a b := by
    apply ConcreteCategory.hom_ext
    intro p
    exact map_mul (algebraMap (ZMod 2) (DualNumber (ZMod 2))) a b

/-- The square-zero family which is `ε` on `true` and zero on `false`. -/
private def varying : Bool ⟶ DualNumber (ZMod 2) :=
  ↾fun b ↦ if b then DualNumber.eps else 0

private theorem varying_sq : varying * varying = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change varying b * varying b = 0
  cases b <;> simp [varying]

example : varying true ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hs

/-- The `Bool`-point of `D` corresponding to the varying square-zero family. -/
private def dualPoint : Bool ⟶ firstOrderInfinitesimals (C := Type) (DualNumber (ZMod 2)) :=
  firstOrderInfinitesimals.lift varying varying_sq

example :
    ((dualNumberRepresentableBy charTwoScalars).homEquiv dualPoint :
      PointHom charTwoScalars (DualNumber (ZMod 2)) Bool) DualNumber.eps true =
        DualNumber.eps := by
  rw [dualNumber_homEquiv_eps, dualPoint, firstOrderInfinitesimals.lift_ι]
  rfl

example (q : 𝟙_ (Type 0) ⟶ Bool) (h : q PUnit.unit = false) :
    ((dualNumberRepresentableBy charTwoScalars).homEquiv (q ≫ dualPoint) :
      PointHom charTwoScalars (DualNumber (ZMod 2)) (𝟙_ (Type 0)))
        DualNumber.eps PUnit.unit = 0 := by
  rw [dualNumber_homEquiv_eps, Category.assoc, dualPoint, firstOrderInfinitesimals.lift_ι]
  change (if q PUnit.unit then DualNumber.eps else 0) = _
  rw [h]
  rfl

/-- The unital algebra point given independently by the dual-number universal property. -/
private def varyingPoint : PointHom charTwoScalars (DualNumber (ZMod 2)) Bool :=
  letI := PolynomialLocus.scalarAlgebra (DualNumber (ZMod 2)) charTwoScalars Bool
  DualNumber.lift ⟨(Algebra.ofId _ _, varying), varying_sq, fun _ ↦ Commute.all ..⟩

private theorem varyingPoint_eps : varyingPoint DualNumber.eps = varying := by
  let := PolynomialLocus.scalarAlgebra (DualNumber (ZMod 2)) charTwoScalars Bool
  exact DualNumber.lift_apply_eps _

/-- The inverse classifier reads the supplied algebra point's varying image of `ε`. -/
example :
    (dualNumberRepresentableBy charTwoScalars).homEquiv.symm varyingPoint ≫
      firstOrderInfinitesimals.ι (DualNumber (ZMod 2)) = varying :=
  (dualNumber_homEquiv_symm_ι charTwoScalars varyingPoint).trans varyingPoint_eps

/-- Inverting the restricted algebra point gives the zero coordinate over `false`. -/
example (q : 𝟙_ (Type 0) ⟶ Bool) (h : q PUnit.unit = false) :
    (((dualNumberRepresentableBy charTwoScalars).homEquiv.symm
      ((presheaf charTwoScalars (DualNumber (ZMod 2))).map q.op varyingPoint)) ≫
        firstOrderInfinitesimals.ι (DualNumber (ZMod 2))) PUnit.unit = 0 := by
  rw [dualNumber_homEquiv_symm_ι, presheaf_map_apply, varyingPoint_eps]
  change varying (q PUnit.unit) = 0
  rw [h]
  rfl

example (X : Type) (e : (presheaf charTwoScalars (DualNumber (ZMod 2))).RepresentableBy X) :
    basepoint e (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) ≫ (isoDualNumber e).hom =
      firstOrderInfinitesimals.zero (DualNumber (ZMod 2)) := basepoint_comp_isoDualNumber e

example (X : Type) (e : (presheaf charTwoScalars (DualNumber (ZMod 2))).RepresentableBy X)
    (x : Bool ⟶ X) :
    ((((x ≫ (isoDualNumber e).hom) ≫ firstOrderInfinitesimals.ι (DualNumber (ZMod 2))) :
      Bool ⟶ DualNumber (ZMod 2))) =
      (e.homEquiv x : PointHom charTwoScalars (DualNumber (ZMod 2)) Bool) DualNumber.eps := by
  rw [← dualNumber_homEquiv_eps charTwoScalars, isoDualNumber, homEquiv_comp_uniqueUpToIso]

example (X : Type) (e : (presheaf charTwoScalars (DualNumber (ZMod 2))).RepresentableBy X)
    (x : Bool ⟶ firstOrderInfinitesimals (C := Type) (DualNumber (ZMod 2))) :
    (e.homEquiv (x ≫ (isoDualNumber e).inv) : PointHom charTwoScalars (DualNumber (ZMod 2)) Bool)
      DualNumber.eps = x ≫ firstOrderInfinitesimals.ι _ := by
  rw [isoDualNumber, homEquiv_comp_uniqueUpToIso_inv, dualNumber_homEquiv_eps]

end CharacteristicTwo

end WeilSpectrumTest
