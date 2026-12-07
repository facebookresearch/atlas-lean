/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
# Relative spectra and external scalar extension

Given a unital global `L`-scalar map for a commutative ring object and a `K`-algebra structure
on `L`, its stage algebras over `K` and `L` form a scalar tower. The native tensor adjunction
then identifies relative `K`-algebra points of `W` with relative `L`-algebra points of
`W ⊗[K] L`. This identification respects stage restriction and algebra maps in `W`.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct AddMonObj MonObj RingObj CommRingObj

universe u v uk ul w w'

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {K : Type uk} [CommRing K]

section Points

variable {L : Type ul} [CommRing L] [Algebra K L] (scalars : L →+* (𝟙_ C ⟶ R))
  (W : Type w) [CommRing W] [Algebra K W]

/-- Extend or restrict relative algebra points along the native external scalar extension.
The stage uses the given global `L`-scalar map and its composite with `algebraMap K L`. -/
def externalScalarPointEquiv (T : C) :
    PointHom (scalars.comp (algebraMap K L)) W T ≃ PointHom scalars (W ⊗[K] L) T := by
  letI := PolynomialLocus.scalarAlgebra R scalars T
  letI := PolynomialLocus.scalarAlgebra R (scalars.comp (algebraMap K L)) T
  letI : IsScalarTower K L (T ⟶ R) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (AlgHom.liftEquiv K L W (T ⟶ R)).trans
    (AlgEquiv.arrowCongr (Algebra.TensorProduct.commRight K L W) AlgEquiv.refl)

/-- On a pure tensor the extended point multiplies the original value by the specified
`L`-scalar restricted to the stage. -/
theorem externalScalarPointEquiv_tmul (T : C)
    (g : PointHom (scalars.comp (algebraMap K L)) W T) (a : W) (b : L) :
    externalScalarPointEquiv scalars W T g (a ⊗ₜ[K] b) = (toUnit T ≫ scalars b) * g a := by
  let _ := PolynomialLocus.scalarAlgebra R scalars T
  let _ := PolynomialLocus.scalarAlgebra R (scalars.comp (algebraMap K L)) T
  let _ : IsScalarTower K L (T ⟶ R) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change AlgHom.liftEquiv K L W (T ⟶ R) g (b ⊗ₜ[K] a) = _
  rw [AlgHom.liftEquiv_tmul, Algebra.smul_def, PolynomialLocus.scalarAlgebra_algebraMap]

/-- Restricting a point from the scalar extension reads its value on `a ⊗ 1`. -/
theorem externalScalarPointEquiv_symm_apply (T : C) (g : PointHom scalars (W ⊗[K] L) T) (a : W) :
    (externalScalarPointEquiv scalars W T).symm g a = g (a ⊗ₜ[K] (1 : L)) := rfl

end Points

section Presheaves

variable {L : Type w} [CommRing L] [Algebra K L] (scalars : L →+* (𝟙_ C ⟶ R))
  (W : Type w) [CommRing W] [Algebra K W]

/-- The relative spectrum of the external scalar extension is isomorphic to the original
relative spectrum with scalars restricted to `K`. Both presheaves use the same ring object. -/
def externalScalarExtensionIso :
    presheaf (scalars.comp (algebraMap K L)) W ≅ presheaf scalars (W ⊗[K] L) :=
  NatIso.ofComponents (fun T ↦ (externalScalarPointEquiv scalars W T.unop).toIso) (by
    intro U V q
    let _ := PolynomialLocus.scalarAlgebra R scalars U.unop
    let _ := PolynomialLocus.scalarAlgebra R scalars V.unop
    apply ConcreteCategory.hom_ext
    intro g
    change externalScalarPointEquiv scalars W V.unop
      ((presheaf (scalars.comp (algebraMap K L)) W).map q g) =
        (presheaf scalars (W ⊗[K] L)).map q (externalScalarPointEquiv scalars W U.unop g)
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [externalScalarPointEquiv_tmul, presheaf_map_apply, presheaf_map_apply,
        externalScalarPointEquiv_tmul]
      let ρ := PolynomialLocus.scalarRestriction R scalars q.unop
      change (toUnit V.unop ≫ scalars b) * ρ (g a) = ρ ((toUnit U.unop ≫ scalars b) * g a)
      rw [map_mul]
      exact congrArg (fun s : V.unop ⟶ R ↦ s * ρ (g a)) (ρ.commutes b).symm
    | add x y hx hy => simp only [map_add, hx, hy])

variable {A : Type w} [CommRing A] [Algebra K A]
  {B : Type w'} [CommRing B] [Algebra K B]

/-- The scalar extension of an external algebra map, using the tensor map with the scalar
factor on the right. -/
def externalScalarExtensionMap (f : A →ₐ[K] B) : A ⊗[K] L →ₐ[L] B ⊗[K] L :=
  (Algebra.TensorProduct.commRight K L B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id L L) f).comp
      (Algebra.TensorProduct.commRight K L A).symm.toAlgHom)

/-- External scalar extension sends `a ⊗ b` to `f a ⊗ b`. -/
theorem externalScalarExtensionMap_tmul (f : A →ₐ[K] B) (a : A) (b : L) :
    externalScalarExtensionMap (L := L) f (a ⊗ₜ[K] b) = f a ⊗ₜ[K] b := rfl

/-- The spectrum comparison commutes with the actual transformations induced contravariantly
by an external algebra map and by its scalar extension. -/
theorem externalScalarExtensionIso_natural {D E : CommAlgCat.{w} K} (f : D ⟶ E) :
    (presheafFunctor (scalars.comp (algebraMap K L))).map f.op ≫
        (externalScalarExtensionIso scalars (D : Type w)).hom =
      (externalScalarExtensionIso scalars (E : Type w)).hom ≫
        (presheafFunctor scalars).map
          (CommAlgCat.ofHom (externalScalarExtensionMap (L := L) f.hom)).op := by
  apply NatTrans.ext
  funext T
  let _ := PolynomialLocus.scalarAlgebra R scalars T.unop
  let _ := PolynomialLocus.scalarAlgebra R (scalars.comp (algebraMap K L)) T.unop
  apply ConcreteCategory.hom_ext
  intro g
  let point : PointHom (scalars.comp (algebraMap K L)) (E : Type w) T.unop := g
  change externalScalarPointEquiv scalars (D : Type w) T.unop (point.comp f.hom) =
    (externalScalarPointEquiv scalars (E : Type w) T.unop point).comp
      (externalScalarExtensionMap (L := L) f.hom)
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [externalScalarPointEquiv_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      externalScalarExtensionMap_tmul, externalScalarPointEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Presheaves

end CategoryTheory.WeilSpectrum
