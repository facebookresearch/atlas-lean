/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundCoefficientHom

/-!
# Balanced tensor–Hom over an arbitrary commutative ground ring

For a right module `N` over a possibly noncommutative `k`-algebra `A`,
a left `A`-module `X` and a ground module `I`, there is a ground-linear
adjunction between `Hom_A(X, Hom_k(N,I))` and `Hom_k(N ⊗_A X,I)`.
Uncurrying evaluates `f(x)(n)` on the original balanced representative;
currying recovers exactly that value. Balancing is precisely the given
right action on `N` and the native precomposition action on Hom.

The adjunction is natural contravariantly in both `N` and `X` and
covariantly in `I`. It retains arbitrary ground rings, independent
carrier universes and the actual ground restrictions. No algebra action
on the target, flatness or projectivity is required.
-/

@[expose] public section
noncomputable section

universe uk uA w z t

open CategoryTheory MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{w} Aᵐᵒᵖ) (X : ModuleCat.{z} A) (I : ModuleCat.{t} k)

/-- The actual ground-bilinear evaluation pairing of an algebra-linear
map into the right-coefficient Hom module. -/
def groundTensorHomPairing (f : X →ₗ[A] rightCoefficientHom k A N I) :
    N →ₗ[k] X →ₗ[k] I where
  toFun n :=
    { toFun := fun x => f x n
      map_add' x y := by
        exact congrArg (fun h : rightCoefficientHom k A N I => h n) (f.map_add x y)
      map_smul' r x := by
        change f ((algebraMap k A r) • x) n = r • f x n
        rw [f.map_smul, rightCoefficientHom_smul_apply]
        exact (f x).map_smul r n }
  map_add' n m := by
    ext x
    exact (f x).map_add n m
  map_smul' r n := by
    ext x
    exact (f x).map_smul r n

/-- Algebra-linearity gives balancing of the evaluation pairing. -/
theorem groundTensorHomPairing_balanced (f : X →ₗ[A] rightCoefficientHom k A N I)
    (a : A) (n : N) (x : X) :
    groundTensorHomPairing k A N X I f (op a • n) x =
      groundTensorHomPairing k A N X I f n (a • x) := by
  change f x (op a • n) = f (a • x) n
  rw [f.map_smul, rightCoefficientHom_smul_apply]

/-- Uncurrying is the native balanced lift of actual evaluation. -/
def groundTensorHomUncurry (f : X →ₗ[A] rightCoefficientHom k A N I) :
    TensorProduct.Balanced k A N X →ₗ[k] I :=
  TensorProduct.Balanced.lift (groundTensorHomPairing k A N X I f)
    (groundTensorHomPairing_balanced k A N X I f)

@[simp]
theorem groundTensorHomUncurry_mk (f : X →ₗ[A] rightCoefficientHom k A N I)
    (n : N) (x : X) :
    groundTensorHomUncurry k A N X I f (TensorProduct.Balanced.mk k A N X n x) = f x n :=
  TensorProduct.Balanced.lift_mk (groundTensorHomPairing k A N X I f)
    (groundTensorHomPairing_balanced k A N X I f) n x

/-- Currying recovers the actual algebra-linear Hom-valued map. -/
def groundTensorHomCurry (g : TensorProduct.Balanced k A N X →ₗ[k] I) :
    X →ₗ[A] rightCoefficientHom k A N I where
  toFun x :=
    { toFun := fun n => g (TensorProduct.Balanced.mk k A N X n x)
      map_add' n m := by
        have h := LinearMap.congr_fun ((TensorProduct.Balanced.mk k A N X).map_add n m) x
        exact (congrArg g h).trans (g.map_add _ _)
      map_smul' r n := by
        have h := LinearMap.congr_fun ((TensorProduct.Balanced.mk k A N X).map_smul r n) x
        exact (congrArg g h).trans (g.map_smul r _) }
  map_add' x y := by
    ext n
    have h := (TensorProduct.Balanced.mk k A N X n).map_add x y
    exact (congrArg g h).trans (g.map_add _ _)
  map_smul' a x := by
    ext n
    rw [rightCoefficientHom_smul_apply]
    change g (TensorProduct.Balanced.mk k A N X n (a • x)) =
      g (TensorProduct.Balanced.mk k A N X (op a • n) x)
    exact congrArg g (TensorProduct.Balanced.balance k A N X a n x).symm

@[simp]
theorem groundTensorHomCurry_apply (g : TensorProduct.Balanced k A N X →ₗ[k] I)
    (x : X) (n : N) :
    groundTensorHomCurry k A N X I g x n = g (TensorProduct.Balanced.mk k A N X n x) := rfl

/-- The actual balanced tensor–Hom ground-linear equivalence. -/
def groundTensorHomEquiv :
    (X →ₗ[A] rightCoefficientHom k A N I) ≃ₗ[k]
      (TensorProduct.Balanced k A N X →ₗ[k] I) where
  toFun := groundTensorHomUncurry k A N X I
  invFun := groundTensorHomCurry k A N X I
  left_inv f := by
    ext x n
    rw [groundTensorHomCurry_apply, groundTensorHomUncurry_mk]
  right_inv g := by
    apply TensorProduct.Balanced.hom_ext
    intro n x
    rw [groundTensorHomUncurry_mk, groundTensorHomCurry_apply]
  map_add' f g := by
    apply TensorProduct.Balanced.hom_ext
    intro n x
    rw [groundTensorHomUncurry_mk, groundTensorHomUncurry_mk,
      groundTensorHomUncurry_mk]
    rfl
  map_smul' r f := by
    apply TensorProduct.Balanced.hom_ext
    intro n x
    change groundTensorHomUncurry k A N X I (r • f)
      (TensorProduct.Balanced.mk k A N X n x) =
      r • groundTensorHomUncurry k A N X I f (TensorProduct.Balanced.mk k A N X n x)
    rw [groundTensorHomUncurry_mk, groundTensorHomUncurry_mk]
    change (r • f x) n = r • f x n
    exact rightCoefficientHom_ground_smul_apply k A N I r (f x) n

@[simp]
theorem groundTensorHomEquiv_mk (f : X →ₗ[A] rightCoefficientHom k A N I)
    (n : N) (x : X) :
    groundTensorHomEquiv k A N X I f (TensorProduct.Balanced.mk k A N X n x) = f x n :=
  groundTensorHomUncurry_mk k A N X I f n x

/-- Naturality in every actual left algebra module map. -/
theorem groundTensorHomEquiv_naturality_left {X' : ModuleCat.{z} A} (u : X' ⟶ X)
    (f : X →ₗ[A] rightCoefficientHom k A N I) :
    groundTensorHomEquiv k A N X' I (f.comp u.hom) =
      (groundTensorHomEquiv k A N X I f).comp (ModuleCat.BalancedTensor.map k A N u).hom := by
  apply TensorProduct.Balanced.hom_ext
  intro n x
  rw [groundTensorHomEquiv_mk]
  change f (u.hom x) n = groundTensorHomEquiv k A N X I f
    ((ModuleCat.BalancedTensor.map k A N u).hom (TensorProduct.Balanced.mk k A N X' n x))
  rw [ModuleCat.BalancedTensor.map_mk, groundTensorHomEquiv_mk]

/-- Naturality converts covariance of a right tensor coefficient map
into contravariance of the actual Hom coefficient map. -/
theorem groundTensorHomEquiv_naturality_coefficient
    {N' : ModuleCat.{w} Aᵐᵒᵖ} (g : N ⟶ N')
    (f : X →ₗ[A] rightCoefficientHom k A N' I) :
    groundTensorHomEquiv k A N X I
        ((rightCoefficientHomPrecomp k A g I).hom.comp f) =
      (groundTensorHomEquiv k A N' X I f).comp (groundCoefficientComponent k A g X).hom := by
  apply TensorProduct.Balanced.hom_ext
  intro n x
  rw [groundTensorHomEquiv_mk]
  change (rightCoefficientHomPrecomp k A g I).hom (f x) n =
    groundTensorHomEquiv k A N' X I f
      ((groundCoefficientComponent k A g X).hom (TensorProduct.Balanced.mk k A N X n x))
  rw [rightCoefficientHomPrecomp_apply, groundCoefficientComponent_mk, groundTensorHomEquiv_mk]

/-- Naturality in a ground target morphism requires no algebra action
on either target. -/
theorem groundTensorHomEquiv_naturality_target {I' : ModuleCat.{t} k} (h : I ⟶ I')
    (f : X →ₗ[A] rightCoefficientHom k A N I) :
    groundTensorHomEquiv k A N X I'
        ((rightCoefficientHomPostcomp k A N h).hom.comp f) =
      h.hom.comp (groundTensorHomEquiv k A N X I f) := by
  apply TensorProduct.Balanced.hom_ext
  intro n x
  rw [groundTensorHomEquiv_mk]
  change (rightCoefficientHomPostcomp k A N h).hom (f x) n =
    h.hom (groundTensorHomEquiv k A N X I f (TensorProduct.Balanced.mk k A N X n x))
  rw [rightCoefficientHomPostcomp_apply, groundTensorHomEquiv_mk]

end ModuleCat.BalancedTensor
