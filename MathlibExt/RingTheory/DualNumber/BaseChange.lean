/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Derivation.Along
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Scalar extension of dual numbers

For independently sized commutative semirings `R`, `A` and an `R`-algebra structure on
`A`, the tensor algebra `A ⊗[R] R[ε]` is identified with `A[ε]`. The forward
map sends `a ⊗ (r,s)` to `(r • a,s • a)`; its inverse sends `(a,b)` to
`a ⊗ 1 + b ⊗ ε`. Both are `R`-algebra maps, and the identification is natural
in `R`-algebra maps of the coefficient algebra.

A map `F : B →ₐ[R] A[ε]` also extends to `B[ε] →ₐ[R] A[ε]` by sending the
fresh `ε` to `ε`; for `B = A[ε]` and `F` the identity this is the diagonal
`(a + b ε₁) + (c + d ε₁) ε₂ ↦ a + (b + c) ε`.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace DualNumber
universe uR uA uB uM uN
variable (R : Type uR) [CommSemiring R]

/-- For an `R`-module `M`, the `R`-linear equivalence `M ⊗[R] R[ε] ≃ₗ[R] M × M`
sending `m ⊗ (r, s)` to `(r • m, s • m)`. -/
def tensorLinearEquivPair (M : Type uM) [AddCommMonoid M] [Module R M] :
    M ⊗[R] DualNumber R ≃ₗ[R] M × M :=
  (TensorProduct.prodRight R R M R R).trans
    ((TensorProduct.rid R M).prodCongr (TensorProduct.rid R M))

/-- The two coefficients of a pure tensor under `tensorLinearEquivPair`. -/
@[simp]
lemma tensorLinearEquivPair_tmul (M : Type uM) [AddCommMonoid M] [Module R M]
    (m : M) (z : DualNumber R) :
    tensorLinearEquivPair R M (m ⊗ₜ[R] z) = (z.fst • m, z.snd • m) := rfl

/-- `tensorLinearEquivPair` is natural in `R`-linear maps `f : M →ₗ[R] N`: the
coefficients of `TensorProduct.map f LinearMap.id z` are the images under `f` of
the coefficients of `z`. -/
lemma tensorLinearEquivPair_natural (M : Type uM) (N : Type uN) [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (z : M ⊗[R] DualNumber R) :
    tensorLinearEquivPair R N (TensorProduct.map f LinearMap.id z) =
      (f (tensorLinearEquivPair R M z).1, f (tensorLinearEquivPair R M z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul m d =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, tensorLinearEquivPair_tmul,
      tensorLinearEquivPair_tmul, map_smul, map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add]
    rfl

variable (A : Type uA) [CommSemiring A] [Algebra R A]

/-- The algebra map `A ⊗[R] R[ε] →ₐ[R] A[ε]` determined by
`a ↦ (a,0)` and `(r,s) ↦ (algebraMap R A r, algebraMap R A s)`. -/
def tensorToBaseChange : A ⊗[R] DualNumber R →ₐ[R] DualNumber A :=
  Algebra.TensorProduct.lift (TrivSqZeroExt.inlAlgHom R A A)
    (mapAlgHom (Algebra.ofId R A)) (fun _ _ ↦ Commute.all _ _)

/-- On a pure tensor, `tensorToBaseChange R A (a ⊗ z) = (z.fst • a, z.snd • a)`. -/
@[simp]
lemma tensorToBaseChange_tmul (a : A) (z : DualNumber R) :
    tensorToBaseChange R A (a ⊗ₜ[R] z) = (z.fst • a, z.snd • a) := by
  rw [tensorToBaseChange, Algebra.TensorProduct.lift_tmul]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, fst_mapAlgHom]
    simp [Algebra.smul_def, mul_comm]
  · rw [snd_mul, snd_mapAlgHom]
    simp [Algebra.smul_def, mul_comm]

/-- The `R`-algebra map `A[ε] →ₐ[R] A ⊗[R] R[ε]` sending a coefficient `a` to
`a ⊗ 1` and `ε` to `1 ⊗ ε`. -/
def baseChangeToTensor : DualNumber A →ₐ[R] A ⊗[R] DualNumber R :=
  lift ⟨(Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight (eps : DualNumber R)),
    by rw [← map_mul]; simp,
    fun a ↦ Commute.all
      (Algebra.TensorProduct.includeRight (eps : DualNumber R) : A ⊗[R] DualNumber R)
      (Algebra.TensorProduct.includeLeft a : A ⊗[R] DualNumber R)⟩

/-- `baseChangeToTensor R A` sends `(a, b)` to `a ⊗ 1 + b ⊗ ε`. -/
@[simp]
lemma baseChangeToTensor_apply (z : DualNumber A) :
    baseChangeToTensor R A z = z.fst ⊗ₜ[R] 1 + z.snd ⊗ₜ[R] (eps : DualNumber R) := by
  rw [baseChangeToTensor, lift_apply_apply]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The `R`-algebra equivalence `A ⊗[R] R[ε] ≃ₐ[R] A[ε]` with forward map
`tensorToBaseChange R A`, `a ⊗ z ↦ (z.fst • a, z.snd • a)`, and inverse
`baseChangeToTensor R A`, `z ↦ z.fst ⊗ 1 + z.snd ⊗ ε`. -/
def tensorAlgEquivBaseChange : A ⊗[R] DualNumber R ≃ₐ[R] DualNumber A :=
  AlgEquiv.ofAlgHom (tensorToBaseChange R A) (baseChangeToTensor R A)
    (by
      ext z <;> simp)
    (by
      apply Algebra.TensorProduct.ext
      · ext a
        simp [baseChangeToTensor, tensorToBaseChange]
      · apply DualNumber.algHom_ext
        simp [baseChangeToTensor, tensorToBaseChange, mapAlgHom])

/-- The forward scalar-extension map is `tensorToBaseChange R A`. -/
@[simp]
lemma tensorAlgEquivBaseChange_apply (z : A ⊗[R] DualNumber R) :
    tensorAlgEquivBaseChange R A z = tensorToBaseChange R A z := rfl

/-- The inverse scalar-extension map is `baseChangeToTensor R A`. -/
@[simp]
lemma tensorAlgEquivBaseChange_symm_apply (z : DualNumber A) :
    (tensorAlgEquivBaseChange R A).symm z = baseChangeToTensor R A z := rfl

/-- Scalar extension commutes with an algebra map `f : A →ₐ[R] B` on the
coefficient algebra; all scalar and carrier universes are independent. -/
lemma mapAlgHom_tensorToBaseChange {B : Type uB} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) (z : A ⊗[R] DualNumber R) :
    mapAlgHom f (tensorToBaseChange R A z) =
      tensorToBaseChange R B
        (Algebra.TensorProduct.map f (AlgHom.id R (DualNumber R)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a d =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    apply TrivSqZeroExt.ext
    · rw [fst_mapAlgHom]
      simpa only [tensorToBaseChange_tmul, TrivSqZeroExt.fst] using map_smul f d.fst a
    · rw [snd_mapAlgHom]
      simpa only [tensorToBaseChange_tmul, TrivSqZeroExt.snd] using map_smul f d.snd a
  | add x y hx hy => simp only [map_add, hx, hy]

end DualNumber

namespace DualNumber

universe uR uA uB

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]

/-- Given `F : B →ₐ[R] A[ε]`, substitute it into the coefficient algebra of
`B[ε]` and send its fresh `ε` to the `ε` of `A[ε]`. Its value is
`F z.fst + F z.snd * ε`, with coefficients
`((F z.fst).fst, (F z.fst).snd + (F z.snd).fst)`. -/
def substitution (F : B →ₐ[R] DualNumber A) : DualNumber B →ₐ[R] DualNumber A :=
  lift ⟨(F, eps), eps_mul_eps, fun _ ↦ commute_eps_left _⟩

/-- Reduction of the substitution of `F` into `z` is `(F z.fst).fst`. -/
@[simp]
lemma fst_substitution (F : B →ₐ[R] DualNumber A) (z : DualNumber B) :
    (substitution F z).fst = (F z.fst).fst := by
  simp [substitution, lift_apply_apply]

/-- The tangent coefficient of substitution is `(F z.fst).snd + (F z.snd).fst`. -/
@[simp]
lemma snd_substitution (F : B →ₐ[R] DualNumber A) (z : DualNumber B) :
    (substitution F z).snd = (F z.fst).snd + (F z.snd).fst := by
  simp [substitution, lift_apply_apply]

end DualNumber
