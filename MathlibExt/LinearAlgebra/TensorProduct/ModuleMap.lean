/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Module.Bimodule
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Maps respecting commuting tensor-algebra actions

Let k be a commutative semiring and A,B k-algebras, allowing noncommutative factors.
The k-modules M,N have A- and B-module structures compatible with their ground scalar
actions, and the two factor actions commute. The tensor action is (a⊗b)•x=a•(b•x).
A k-linear map respecting both factor actions becomes A⊗_kB-linear. Restricting a tensor
linear map to either factor retains its values, and restricting the constructed maps back
to k recovers the original ground-linear map.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u a b m n p

namespace TensorProduct.Algebra

variable {k : Type u} [CommSemiring k]
  {A : Type a} {B : Type b} [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B]
  {M : Type m} {N : Type n}
  [AddCommMonoid M] [AddCommMonoid N]
  [Module k M] [Module k N]
  [Module A M] [Module A N] [Module B M] [Module B N]
  [IsScalarTower k A M] [IsScalarTower k A N]
  [IsScalarTower k B M] [IsScalarTower k B N]
  [SMulCommClass A B M] [SMulCommClass A B N]

/-- Over a commutative semiring k, for modules with ground-compatible commuting actions of
k-algebras A,B, turn a k-linear f satisfying f(a•x)=a•f(x) and f(b•x)=b•f(x) into an
A⊗_kB-linear map with value f(x). -/
def ofLinearMap (f : M →ₗ[k] N)
    (hA : ∀ (a : A) (x : M), f (a • x) = a • f x)
    (hB : ∀ (b : B) (x : M), f (b • x) = b • f x) :
    letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
    letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
    M →ₗ[A ⊗[k] B] N := by
  letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro z x
  change f (z • x) = z • f x
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [smul_def, smul_def, hA, hB]
  | add z w hz hw => rw [add_smul, f.map_add, hz, hw, add_smul]

@[simp]
theorem ofLinearMap_apply (f : M →ₗ[k] N) (hA hB) (x : M) :
    ofLinearMap (k := k) (A := A) (B := B) f hA hB x = f x := rfl

/-- Over a commutative semiring k, restrict an A⊗_kB-linear map between modules with compatible
commuting A,B-actions to an A-linear map with the same values. -/
def toLeftLinearMap
    (f : letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
      letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
      M →ₗ[A ⊗[k] B] N) : M →ₗ[A] N := by
  letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro a x
  simpa only [RingHom.id_apply, smul_def, one_smul] using f.map_smul (a ⊗ₜ[k] (1 : B)) x

/-- Over a commutative semiring k, restrict an A⊗_kB-linear map between modules with compatible
commuting A,B-actions to a B-linear map with the same values. -/
def toRightLinearMap
    (f : letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
      letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
      M →ₗ[A ⊗[k] B] N) : M →ₗ[B] N := by
  letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro b x
  simpa only [RingHom.id_apply, smul_def, one_smul] using f.map_smul ((1 : A) ⊗ₜ[k] b) x

@[simp]
theorem toLeftLinearMap_apply
    (f : letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
      letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
      M →ₗ[A ⊗[k] B] N) (x : M) : toLeftLinearMap f x = f x := rfl

@[simp]
theorem toRightLinearMap_apply
    (f : letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
      letI : Module (A ⊗[k] B) N := TensorProduct.Algebra.module
      M →ₗ[A ⊗[k] B] N) (x : M) : toRightLinearMap f x = f x := rfl

/-- Over a commutative semiring k and compatible commuting algebra actions, constructing the
tensor-linear map of an A,B-equivariant k-linear f, restricting to A and then to k, recovers f
as a k-linear map. -/
@[simp]
theorem toLeftLinearMap_ofLinearMap (f : M →ₗ[k] N) (hA hB) :
    (toLeftLinearMap (k := k) (A := A) (B := B)
      (ofLinearMap (k := k) (A := A) (B := B) f hA hB)).restrictScalars k = f := by
  apply LinearMap.ext
  intro x
  rfl

/-- Over a commutative semiring k and compatible commuting algebra actions, constructing the
tensor-linear map of an A,B-equivariant k-linear f, restricting to B and then to k, recovers f
as a k-linear map. -/
@[simp]
theorem toRightLinearMap_ofLinearMap (f : M →ₗ[k] N) (hA hB) :
    (toRightLinearMap (k := k) (A := A) (B := B)
      (ofLinearMap (k := k) (A := A) (B := B) f hA hB)).restrictScalars k = f := by
  apply LinearMap.ext
  intro x
  rfl

end TensorProduct.Algebra
