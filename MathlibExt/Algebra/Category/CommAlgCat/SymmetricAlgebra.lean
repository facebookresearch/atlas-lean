/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialResolution

/-!
# Symmetric-algebra adjunction and bar resolution

Let `k` be a commutative ring. Symmetric algebra is left adjoint to the
forgetful functor from commutative `k`-algebras to `k`-modules. This adjunction
defines a comonad and an augmented simplicial bar resolution.

For an algebra `A`, the polynomial-to-symmetric comparison sends each `X a`
to `ι a` and preserves the comonad counit and comultiplication. A module
free on `X` has symmetric algebra isomorphic to `MvPolynomial X k`.
The base and carrier universes are independent. The adjunction applies to
arbitrary modules; the polynomial comparison uses the specified free module.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CommAlgCat

variable (k : Type u) [CommRing k]

/-- The forgetful functor from commutative `k`-algebras to `k`-modules. -/
abbrev forgetModule : CommAlgCat.{max u v} k ⥤ ModuleCat.{max u v} k :=
  forget₂ (CommAlgCat.{max u v} k) (AlgCat.{max u v} k) ⋙
    forget₂ (AlgCat.{max u v} k) (ModuleCat.{max u v} k)

@[simp]
theorem forgetModule_map_hom {A B : CommAlgCat.{max u v} k} (f : A ⟶ B) :
    ((forgetModule.{u, v} k).map f).hom = f.hom.toLinearMap := rfl

/-- Symmetric algebra on modules, with algebra maps extending the given linear maps. -/
def symmetricAlgebraFunctor : ModuleCat.{max u v} k ⥤ CommAlgCat.{max u v} k where
  obj M := CommAlgCat.of k (SymmetricAlgebra k M)
  map {M N} f := CommAlgCat.ofHom
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι k N).comp f.hom))
  map_id M := by
    apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext
    ext x
    change SymmetricAlgebra.lift
        ((SymmetricAlgebra.ι k M).comp (LinearMap.id : M →ₗ[k] M))
        (SymmetricAlgebra.ι k M x) = SymmetricAlgebra.ι k M x
    simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.id_apply]
  map_comp {M N P} f g := by
    apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext
    ext x
    change SymmetricAlgebra.lift ((SymmetricAlgebra.ι k P).comp (g.hom.comp f.hom))
        (SymmetricAlgebra.ι k M x) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι k P).comp g.hom)
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι k N).comp f.hom)
          (SymmetricAlgebra.ι k M x))
    simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]

@[simp]
theorem symmetricAlgebraFunctor_obj_carrier (M : ModuleCat.{max u v} k) :
    ↥((symmetricAlgebraFunctor.{u, v} k).obj M) = SymmetricAlgebra k M := rfl

theorem symmetricAlgebraFunctor_map_ι {M N : ModuleCat.{max u v} k}
    (f : M ⟶ N) (x : M) :
    ((symmetricAlgebraFunctor.{u, v} k).map f).hom (SymmetricAlgebra.ι k M x) =
      SymmetricAlgebra.ι k N (f.hom x) :=
  SymmetricAlgebra.lift_ι_apply ((SymmetricAlgebra.ι k N).comp f.hom) x

/-- Algebra maps out of `SymmetricAlgebra k M` correspond to linear maps from `M`
to the underlying module of a commutative `k`-algebra. -/
def symmetricAlgebraHomEquiv (M : ModuleCat.{max u v} k)
    (A : CommAlgCat.{max u v} k) :
    ((symmetricAlgebraFunctor.{u, v} k).obj M ⟶ A) ≃
      (M ⟶ (forgetModule.{u, v} k).obj A) where
  toFun f := ModuleCat.ofHom
    ((f.hom : SymmetricAlgebra k M →ₐ[k] A).toLinearMap.comp (SymmetricAlgebra.ι k M))
  invFun f := CommAlgCat.ofHom
    (SymmetricAlgebra.lift (R := k) (M := M) (A := A)
      (show M →ₗ[k] A from f.hom))
  left_inv f := by
    apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext
    exact SymmetricAlgebra.lift_comp_ι (R := k) (M := M) (A := A)
      ((f.hom : SymmetricAlgebra k M →ₐ[k] A).toLinearMap.comp (SymmetricAlgebra.ι k M))
  right_inv f := by
    apply ModuleCat.hom_ext
    exact SymmetricAlgebra.lift_comp_ι (R := k) (M := M) (A := A)
      (show M →ₗ[k] A from f.hom)

theorem symmetricAlgebraHomEquiv_apply (M : ModuleCat.{max u v} k)
    (A : CommAlgCat.{max u v} k) (f : (symmetricAlgebraFunctor.{u, v} k).obj M ⟶ A)
    (x : M) :
    ((symmetricAlgebraHomEquiv.{u, v} k M A) f).hom x =
      f.hom (SymmetricAlgebra.ι k M x) := rfl

theorem symmetricAlgebraHomEquiv_symm_hom (M : ModuleCat.{max u v} k)
    (A : CommAlgCat.{max u v} k) (f : M ⟶ (forgetModule.{u, v} k).obj A) :
    ((symmetricAlgebraHomEquiv.{u, v} k M A).symm f).hom =
      SymmetricAlgebra.lift (R := k) (M := M) (A := A)
        (show M →ₗ[k] A from f.hom) := rfl

/-- Symmetric algebra is left adjoint to the forgetful functor on commutative algebras. -/
def symmetricAlgebraAdjunction :
    symmetricAlgebraFunctor.{u, v} k ⊣ forgetModule.{u, v} k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := symmetricAlgebraHomEquiv.{u, v} k
      homEquiv_naturality_left_symm := by
        intro M' M A f g
        apply CommAlgCat.hom_ext
        apply SymmetricAlgebra.algHom_ext
        ext x
        change SymmetricAlgebra.lift (R := k) (M := M') (A := A)
            (show M' →ₗ[k] A from g.hom.comp f.hom) (SymmetricAlgebra.ι k M' x) =
          SymmetricAlgebra.lift (R := k) (M := M) (A := A)
            (show M →ₗ[k] A from g.hom)
            (SymmetricAlgebra.lift (R := k) (M := M') (A := SymmetricAlgebra k M)
              ((SymmetricAlgebra.ι k M).comp f.hom) (SymmetricAlgebra.ι k M' x))
        simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
      homEquiv_naturality_right := by
        intro M A B f g
        apply ModuleCat.hom_ext
        ext x
        rfl }

@[simp]
theorem symmetricAlgebraAdjunction_homEquiv (M : ModuleCat.{max u v} k)
    (A : CommAlgCat.{max u v} k) :
    (symmetricAlgebraAdjunction.{u, v} k).homEquiv M A =
      symmetricAlgebraHomEquiv.{u, v} k M A := by
  simp only [symmetricAlgebraAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

theorem symmetricAlgebraAdjunction_homEquiv_apply (M : ModuleCat.{max u v} k)
    (A : CommAlgCat.{max u v} k) (f : (symmetricAlgebraFunctor.{u, v} k).obj M ⟶ A)
    (x : M) :
    ((symmetricAlgebraAdjunction.{u, v} k).homEquiv M A f).hom x =
      f.hom (SymmetricAlgebra.ι k M x) := by
  simp only [symmetricAlgebraAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem symmetricAlgebraAdjunction_unit_app_apply (M : ModuleCat.{max u v} k) (x : M) :
    ((symmetricAlgebraAdjunction.{u, v} k).unit.app M).hom x =
      SymmetricAlgebra.ι k M x := by
  change (show M →ₗ[k] SymmetricAlgebra k M from
      ((symmetricAlgebraAdjunction.{u, v} k).unit.app M).hom) x = _
  rw [← (symmetricAlgebraAdjunction.{u, v} k).homEquiv_id M,
    symmetricAlgebraAdjunction_homEquiv]
  change (AlgHom.id k (SymmetricAlgebra k M)) (SymmetricAlgebra.ι k M x) = _
  rfl

@[simp]
theorem symmetricAlgebraAdjunction_counit_app_hom (A : CommAlgCat.{max u v} k) :
    ((symmetricAlgebraAdjunction.{u, v} k).counit.app A).hom =
      SymmetricAlgebra.lift (R := k) (M := A) (A := A)
        (LinearMap.id : A →ₗ[k] A) := by
  change (show SymmetricAlgebra k A →ₐ[k] A from
      ((symmetricAlgebraAdjunction.{u, v} k).counit.app A).hom) = _
  rw [← (symmetricAlgebraAdjunction.{u, v} k).homEquiv_symm_id A,
    symmetricAlgebraAdjunction_homEquiv]
  change SymmetricAlgebra.lift (R := k) (M := A) (A := A)
      (LinearMap.id : A →ₗ[k] A) = _
  rfl

/-- The comonad on commutative algebras with object map `A ↦ SymmetricAlgebra k A`. -/
def symmetricAlgebraComonad : Comonad (CommAlgCat.{max u v} k) :=
  (symmetricAlgebraAdjunction.{u, v} k).toComonad

@[simp]
theorem symmetricAlgebraComonad_obj_carrier (A : CommAlgCat.{max u v} k) :
    ↥((symmetricAlgebraComonad.{u, v} k).obj A) = SymmetricAlgebra k A := rfl

theorem symmetricAlgebraComonad_map_ι {A B : CommAlgCat.{max u v} k}
    (f : A ⟶ B) (a : A) :
    ((symmetricAlgebraComonad.{u, v} k).map f).hom (SymmetricAlgebra.ι k A a) =
      SymmetricAlgebra.ι k B (f.hom a) :=
  symmetricAlgebraFunctor_map_ι.{u, v} k ((forgetModule.{u, v} k).map f) a

theorem symmetricAlgebraComonad_counit_ι (A : CommAlgCat.{max u v} k) (a : A) :
    ((symmetricAlgebraComonad.{u, v} k).ε.app A).hom (SymmetricAlgebra.ι k A a) = a := by
  change ((symmetricAlgebraAdjunction.{u, v} k).counit.app A).hom
    (SymmetricAlgebra.ι k A a) = a
  rw [symmetricAlgebraAdjunction_counit_app_hom]
  exact SymmetricAlgebra.lift_ι_apply (LinearMap.id : A →ₗ[k] A) a

theorem symmetricAlgebraComonad_comultiplication_ι
    (A : CommAlgCat.{max u v} k) (a : A) :
    ((symmetricAlgebraComonad.{u, v} k).δ.app A).hom (SymmetricAlgebra.ι k A a) =
      SymmetricAlgebra.ι k (SymmetricAlgebra k A) (SymmetricAlgebra.ι k A a) := by
  have hmap :
      (show SymmetricAlgebra k A →ₐ[k] SymmetricAlgebra k (SymmetricAlgebra k A) from
        ((symmetricAlgebraFunctor.{u, v} k).map
          ((symmetricAlgebraAdjunction.{u, v} k).unit.app
            ((forgetModule.{u, v} k).obj A))).hom) (SymmetricAlgebra.ι k A a) =
      SymmetricAlgebra.ι k (SymmetricAlgebra k A)
        ((show A →ₗ[k] SymmetricAlgebra k A from
          ((symmetricAlgebraAdjunction.{u, v} k).unit.app
            ((forgetModule.{u, v} k).obj A)).hom) a) :=
    symmetricAlgebraFunctor_map_ι.{u, v} k
      ((symmetricAlgebraAdjunction.{u, v} k).unit.app
        ((forgetModule.{u, v} k).obj A)) a
  have hunit :
      (show A →ₗ[k] SymmetricAlgebra k A from
        ((symmetricAlgebraAdjunction.{u, v} k).unit.app
          ((forgetModule.{u, v} k).obj A)).hom) a = SymmetricAlgebra.ι k A a :=
    symmetricAlgebraAdjunction_unit_app_apply.{u, v} k
      ((forgetModule.{u, v} k).obj A) a
  change (show SymmetricAlgebra k A →ₐ[k] SymmetricAlgebra k (SymmetricAlgebra k A) from
      ((symmetricAlgebraFunctor.{u, v} k).map
        ((symmetricAlgebraAdjunction.{u, v} k).unit.app
          ((forgetModule.{u, v} k).obj A))).hom) (SymmetricAlgebra.ι k A a) = _
  exact hmap.trans (congrArg (SymmetricAlgebra.ι k (SymmetricAlgebra k A)) hunit)

/-- The augmented simplicial bar resolution of the symmetric-algebra comonad. -/
def symmetricAlgebraResolutionFunctor :
    CommAlgCat.{max u v} k ⥤ SimplicialObject.Augmented (CommAlgCat.{max u v} k) :=
  Comonad.resolutionAugmentedFunctor (symmetricAlgebraComonad.{u, v} k)

/-- Symmetric algebra on the free module `X →₀ k` is isomorphic to `MvPolynomial X k`. -/
def symmetricAlgebraFreeModuleIso (X : Type (max u v)) :
    (symmetricAlgebraFunctor.{u, v} k).obj (ModuleCat.of k (X →₀ k)) ≅
      CommAlgCat.of k (MvPolynomial X k) :=
  CommAlgCat.isoMk (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis X k (X →₀ k)))

/-- Evaluate a polynomial variable at its linear symmetric-algebra generator. -/
def polynomialToSymmetricApp (A : CommAlgCat.{max u v} k) :
    (polynomialComonad.{u, v} k).obj A ⟶ (symmetricAlgebraComonad.{u, v} k).obj A :=
  CommAlgCat.ofHom (MvPolynomial.aeval (SymmetricAlgebra.ι k A))

theorem polynomialToSymmetricApp_X (A : CommAlgCat.{max u v} k) (a : A) :
    (polynomialToSymmetricApp.{u, v} k A).hom (MvPolynomial.X a) =
      SymmetricAlgebra.ι k A a := MvPolynomial.aeval_X (SymmetricAlgebra.ι k A) a

/-- The polynomial-to-symmetric comparison is a morphism of comonads. -/
def polynomialToSymmetric :
    polynomialComonad.{u, v} k ⟶ symmetricAlgebraComonad.{u, v} k where
  app A := polynomialToSymmetricApp.{u, v} k A
  naturality {A B} f := by
    let pA : MvPolynomial A k →ₐ[k] SymmetricAlgebra k A :=
      (polynomialToSymmetricApp.{u, v} k A).hom
    let pB : MvPolynomial B k →ₐ[k] SymmetricAlgebra k B :=
      (polynomialToSymmetricApp.{u, v} k B).hom
    let fP : MvPolynomial A k →ₐ[k] MvPolynomial B k :=
      ((polynomialComonad.{u, v} k).map f).hom
    let fS : SymmetricAlgebra k A →ₐ[k] SymmetricAlgebra k B :=
      ((symmetricAlgebraComonad.{u, v} k).map f).hom
    apply CommAlgCat.hom_ext
    change pB.comp fP = fS.comp pA
    apply MvPolynomial.algHom_ext
    intro a
    have hfP : fP (MvPolynomial.X a) = MvPolynomial.X (f.hom a) :=
      polynomialComonad_map_X.{u, v} k f a
    have hpA : pA (MvPolynomial.X a) = SymmetricAlgebra.ι k A a :=
      polynomialToSymmetricApp_X.{u, v} k A a
    have hpB : pB (MvPolynomial.X (f.hom a)) = SymmetricAlgebra.ι k B (f.hom a) :=
      polynomialToSymmetricApp_X.{u, v} k B (f.hom a)
    have hfS : fS (SymmetricAlgebra.ι k A a) = SymmetricAlgebra.ι k B (f.hom a) :=
      symmetricAlgebraComonad_map_ι.{u, v} k f a
    change pB (fP (MvPolynomial.X a)) = fS (pA (MvPolynomial.X a))
    exact (congrArg pB hfP).trans
      (hpB.trans (hfS.symm.trans (congrArg fS hpA).symm))
  app_ε A := by
    let pA : MvPolynomial A k →ₐ[k] SymmetricAlgebra k A :=
      (polynomialToSymmetricApp.{u, v} k A).hom
    let eP : MvPolynomial A k →ₐ[k] A :=
      ((polynomialComonad.{u, v} k).ε.app A).hom
    let eS : SymmetricAlgebra k A →ₐ[k] A :=
      ((symmetricAlgebraComonad.{u, v} k).ε.app A).hom
    apply CommAlgCat.hom_ext
    change eS.comp pA = eP
    apply MvPolynomial.algHom_ext
    intro a
    have hpA : pA (MvPolynomial.X a) = SymmetricAlgebra.ι k A a :=
      polynomialToSymmetricApp_X.{u, v} k A a
    have heS : eS (SymmetricAlgebra.ι k A a) = a :=
      symmetricAlgebraComonad_counit_ι.{u, v} k A a
    have heP : eP (MvPolynomial.X a) = a :=
      polynomialComonad_counit_X.{u, v} k A a
    change eS (pA (MvPolynomial.X a)) = eP (MvPolynomial.X a)
    exact (congrArg eS hpA).trans (heS.trans heP.symm)
  app_δ A := by
    let pA : MvPolynomial A k →ₐ[k] SymmetricAlgebra k A :=
      (polynomialToSymmetricApp.{u, v} k A).hom
    let dP : MvPolynomial A k →ₐ[k] MvPolynomial (MvPolynomial A k) k :=
      ((polynomialComonad.{u, v} k).δ.app A).hom
    let dS : SymmetricAlgebra k A →ₐ[k] SymmetricAlgebra k (SymmetricAlgebra k A) :=
      ((symmetricAlgebraComonad.{u, v} k).δ.app A).hom
    let pPA : MvPolynomial (MvPolynomial A k) k →ₐ[k]
        SymmetricAlgebra k (MvPolynomial A k) :=
      (polynomialToSymmetricApp.{u, v} k ((polynomialComonad.{u, v} k).obj A)).hom
    let sPA : SymmetricAlgebra k (MvPolynomial A k) →ₐ[k]
        SymmetricAlgebra k (SymmetricAlgebra k A) :=
      ((symmetricAlgebraComonad.{u, v} k).map
        (polynomialToSymmetricApp.{u, v} k A)).hom
    apply CommAlgCat.hom_ext
    change dS.comp pA = sPA.comp (pPA.comp dP)
    apply MvPolynomial.algHom_ext
    intro a
    have hpA : pA (MvPolynomial.X a) = SymmetricAlgebra.ι k A a :=
      polynomialToSymmetricApp_X.{u, v} k A a
    have hdS : dS (SymmetricAlgebra.ι k A a) =
        SymmetricAlgebra.ι k (SymmetricAlgebra k A) (SymmetricAlgebra.ι k A a) :=
      symmetricAlgebraComonad_comultiplication_ι.{u, v} k A a
    have hdP : dP (MvPolynomial.X a) = MvPolynomial.X (MvPolynomial.X a) :=
      polynomialComonad_comultiplication_X.{u, v} k A a
    have hpPA : pPA (MvPolynomial.X (MvPolynomial.X a)) =
        SymmetricAlgebra.ι k (MvPolynomial A k) (MvPolynomial.X a) :=
      polynomialToSymmetricApp_X.{u, v} k ((polynomialComonad.{u, v} k).obj A)
        (MvPolynomial.X a)
    have hsPA : sPA (SymmetricAlgebra.ι k (MvPolynomial A k) (MvPolynomial.X a)) =
        SymmetricAlgebra.ι k (SymmetricAlgebra k A) (pA (MvPolynomial.X a)) :=
      symmetricAlgebraComonad_map_ι.{u, v} k
        (polynomialToSymmetricApp.{u, v} k A) (MvPolynomial.X a)
    change dS (pA (MvPolynomial.X a)) = sPA (pPA (dP (MvPolynomial.X a)))
    calc
      dS (pA (MvPolynomial.X a)) = dS (SymmetricAlgebra.ι k A a) := congrArg dS hpA
      _ = SymmetricAlgebra.ι k (SymmetricAlgebra k A) (SymmetricAlgebra.ι k A a) := hdS
      _ = SymmetricAlgebra.ι k (SymmetricAlgebra k A) (pA (MvPolynomial.X a)) :=
        (congrArg (SymmetricAlgebra.ι k (SymmetricAlgebra k A)) hpA).symm
      _ = sPA (SymmetricAlgebra.ι k (MvPolynomial A k) (MvPolynomial.X a)) := hsPA.symm
      _ = sPA (pPA (MvPolynomial.X (MvPolynomial.X a))) := (congrArg sPA hpPA).symm
      _ = sPA (pPA (dP (MvPolynomial.X a))) :=
        (congrArg (fun x : MvPolynomial (MvPolynomial A k) k => sPA (pPA x)) hdP).symm

end CommAlgCat

end
