/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Equivalences of nonunital algebras

An equivalence preserves addition, multiplication and the given scalar action,
without requiring an identity, star, norm or topology. Its inverse preserves
the same operations. A bijective nonunital algebra homomorphism supplies such
an equivalence; a linear equivalence supplies one when it also preserves
multiplication.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe uR uA uB uC

/-- An additive equivalence preserving multiplication and the scalar action,
with exactly the nonunital algebra homomorphism's monoid-action hypotheses. -/
structure NonUnitalAlgEquiv (R : Type uR) (A : Type uA) (B : Type uB)
    [Monoid R] [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B] extends A ≃+ B where
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  map_smul' : ∀ r : R, ∀ x : A, toFun (r • x) = r • toFun x

namespace NonUnitalAlgEquiv

variable {R : Type uR} [Monoid R]
variable {A : Type uA} [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
variable {B : Type uB} [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
variable {C : Type uC} [NonUnitalNonAssocSemiring C] [DistribMulAction R C]

instance : EquivLike (NonUnitalAlgEquiv R A B) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h _ := by
    have hAdd : f.toAddEquiv = g.toAddEquiv := AddEquiv.ext (congrFun h)
    cases f
    cases g
    cases hAdd
    rfl

instance : NonUnitalAlgHomClass (NonUnitalAlgEquiv R A B) R A B where
  map_zero f := f.toAddEquiv.map_zero
  map_add f := f.toAddEquiv.map_add
  map_mul f := f.map_mul'
  map_smulₛₗ f r x := f.map_smul' r x

theorem bijective (f : NonUnitalAlgEquiv R A B) : Function.Bijective f :=
  f.toAddEquiv.bijective

/-- Forget invertibility, retaining the original nonunital scalar-algebra map. -/
def toNonUnitalAlgHom (f : NonUnitalAlgEquiv R A B) : A →ₙₐ[R] B :=
  NonUnitalAlgHomClass.toNonUnitalAlgHom f

@[simp] theorem toNonUnitalAlgHom_apply (f : NonUnitalAlgEquiv R A B) (a : A) :
    f.toNonUnitalAlgHom a = f a := rfl

/-- The identity nonunital algebra equivalence uses the existing scalar action. -/
def refl (R : Type uR) (A : Type uA) [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A] : NonUnitalAlgEquiv R A A where
  toAddEquiv := AddEquiv.refl A
  map_mul' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] theorem refl_apply (a : A) : refl R A a = a := rfl

/-- The inverse equivalence preserves multiplication and the same scalar action. -/
def symm (f : NonUnitalAlgEquiv R A B) : NonUnitalAlgEquiv R B A where
  toAddEquiv := f.toAddEquiv.symm
  map_mul' x y := by
    apply f.toAddEquiv.injective
    change f.toAddEquiv (f.toAddEquiv.symm (x * y)) =
      f.toAddEquiv (f.toAddEquiv.symm x * f.toAddEquiv.symm y)
    rw [f.toAddEquiv.apply_symm_apply]
    change x * y = f.toFun (f.toAddEquiv.symm x * f.toAddEquiv.symm y)
    rw [f.map_mul']
    change x * y = f.toAddEquiv (f.toAddEquiv.symm x) *
      f.toAddEquiv (f.toAddEquiv.symm y)
    rw [f.toAddEquiv.apply_symm_apply, f.toAddEquiv.apply_symm_apply]
  map_smul' r x := by
    apply f.toAddEquiv.injective
    change f.toAddEquiv (f.toAddEquiv.symm (r • x)) =
      f.toAddEquiv (r • f.toAddEquiv.symm x)
    rw [f.toAddEquiv.apply_symm_apply]
    change r • x = f.toFun (r • f.toAddEquiv.symm x)
    rw [f.map_smul']
    change r • x = r • f.toAddEquiv (f.toAddEquiv.symm x)
    rw [f.toAddEquiv.apply_symm_apply]

@[simp] theorem symm_apply_apply (f : NonUnitalAlgEquiv R A B) (a : A) :
    f.symm (f a) = a := f.toAddEquiv.symm_apply_apply a

@[simp] theorem apply_symm_apply (f : NonUnitalAlgEquiv R A B) (b : B) :
    f (f.symm b) = b := f.toAddEquiv.apply_symm_apply b

/-- Compose the actual operation-preserving equivalences in their given order. -/
def trans (f : NonUnitalAlgEquiv R A B) (g : NonUnitalAlgEquiv R B C) :
    NonUnitalAlgEquiv R A C where
  toAddEquiv := f.toAddEquiv.trans g.toAddEquiv
  map_mul' x y := by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [map_mul, map_mul]
  map_smul' r x := by
    change g (f (r • x)) = r • g (f x)
    rw [map_smul, map_smul]

@[simp] theorem trans_apply (f : NonUnitalAlgEquiv R A B) (g : NonUnitalAlgEquiv R B C)
    (a : A) : f.trans g a = g (f a) := rfl

@[ext] theorem ext {f g : NonUnitalAlgEquiv R A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem symm_symm (f : NonUnitalAlgEquiv R A B) : f.symm.symm = f := by
  apply ext
  intro a
  rfl

@[simp] theorem symm_trans_self (f : NonUnitalAlgEquiv R A B) :
    f.symm.trans f = refl R B := by
  apply ext
  intro b
  exact f.apply_symm_apply b

@[simp] theorem self_trans_symm (f : NonUnitalAlgEquiv R A B) :
    f.trans f.symm = refl R A := by
  apply ext
  intro a
  exact f.symm_apply_apply a

/-- A bijective nonunital homomorphism gives an equivalence without a unit premise. -/
noncomputable def ofBijective (f : A →ₙₐ[R] B) (hf : Function.Bijective f) :
    NonUnitalAlgEquiv R A B where
  toAddEquiv :=
    { toEquiv := Equiv.ofBijective f hf
      map_add' := f.map_add }
  map_mul' := f.map_mul
  map_smul' := f.map_smul

@[simp] theorem ofBijective_apply (f : A →ₙₐ[R] B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end NonUnitalAlgEquiv

namespace NonUnitalAlgEquiv

variable {R : Type uR} [Semiring R]
variable {A : Type uA} [NonUnitalNonAssocSemiring A] [Module R A]
variable {B : Type uB} [NonUnitalNonAssocSemiring B] [Module R B]

/-- Forget multiplication while retaining the same additive/scalar equivalence. -/
def toLinearEquiv (f : NonUnitalAlgEquiv R A B) : A ≃ₗ[R] B :=
  { f.toAddEquiv with map_smul' := f.map_smul' }

@[simp] theorem toLinearEquiv_apply (f : NonUnitalAlgEquiv R A B) (a : A) :
    f.toLinearEquiv a = f a := rfl

/-- Upgrade an existing linear equivalence using only a multiplication-preservation proof. -/
def ofLinearEquiv (f : A ≃ₗ[R] B) (h : ∀ x y : A, f (x * y) = f x * f y) :
    NonUnitalAlgEquiv R A B where
  toAddEquiv := f.toAddEquiv
  map_mul' := h
  map_smul' := f.map_smul

@[simp] theorem ofLinearEquiv_apply (f : A ≃ₗ[R] B)
    (h : ∀ x y : A, f (x * y) = f x * f y) (a : A) : ofLinearEquiv f h a = f a := rfl

@[simp] theorem toLinearEquiv_ofLinearEquiv (f : A ≃ₗ[R] B)
    (h : ∀ x y : A, f (x * y) = f x * f y) : (ofLinearEquiv f h).toLinearEquiv = f := by
  apply LinearEquiv.ext
  intro a
  rfl

end NonUnitalAlgEquiv
