/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Evaluation of tensors of scalar functions with algebra coefficients

For a subalgebra `S` of `R`-valued functions and an `R`-algebra `B`, evaluation at a point
extends to an algebra homomorphism `S ⊗[R] B →ₐ[R] B`. If `B` has a finite `R`-basis,
each tensor has a unique family of scalar function coefficients in `S`, obtained using the
base-changed basis. Evaluating the functions gives the coordinates of the evaluated tensor,
so the evaluations jointly separate tensors.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X Y B C : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]
variable (S : Subalgebra R (X → R))

/-- At `x : X`, evaluate the scalar function factor of `S ⊗[R] B`, leaving `B` unchanged.
This is an `R`-algebra homomorphism sending `f ⊗ₜ b` to `f(x) • b`. -/
def tensorEval (B : Type*) [Semiring B] [Algebra R B] (x : X) : S ⊗[R] B →ₐ[R] B :=
  (Algebra.TensorProduct.lid R B).toAlgHom.comp
    (Algebra.TensorProduct.map ((Pi.evalAlgHom R (fun _ : X ↦ R) x).comp S.val) (.id R B))

@[simp]
theorem tensorEval_tmul (x : X) (f : S) (b : B) :
    S.tensorEval B x (f ⊗ₜ[R] b) = f.val x • b := rfl

/-- Simultaneous evaluation is the `R`-algebra homomorphism from `S ⊗[R] B` to the algebra
of `B`-valued functions on `X` whose components are the point evaluations. -/
def tensorEvalPi (B : Type*) [Semiring B] [Algebra R B] : S ⊗[R] B →ₐ[R] (X → B) :=
  AlgHom.pi (S.tensorEval B)

@[simp]
theorem tensorEvalPi_apply (z : S ⊗[R] B) (x : X) :
    S.tensorEvalPi B z x = S.tensorEval B x z := rfl

/-- Pull back the functions of `S` along `g : Y → X` into a subalgebra `T` that contains
all the functions `y ↦ f (g y)` for `f ∈ S`. -/
def functionPrecomp (T : Subalgebra R (Y → R)) (g : Y → X)
    (h : ∀ f : S, (fun y ↦ f.val (g y)) ∈ T) : S →ₐ[R] T :=
  (AlgHom.pi fun y ↦ (Pi.evalAlgHom R (fun _ : X ↦ R) (g y)).comp S.val).codRestrict T h

@[simp]
theorem functionPrecomp_apply (T : Subalgebra R (Y → R)) (g : Y → X)
    (h : ∀ f : S, (fun y ↦ f.val (g y)) ∈ T) (f : S) (y : Y) :
    (S.functionPrecomp T g h f).val y = f.val (g y) := rfl

/-- Evaluation commutes with the tensor of a function-algebra map `f` and a coefficient-algebra
map `φ` if evaluating `f(s)` at `y` agrees with evaluating `s` at `x`, for every `s ∈ S`.
No basis, finiteness, or injectivity hypotheses are needed. -/
theorem tensorEval_comp_map {T : Subalgebra R (Y → R)} {x : X} {y : Y}
    (f : S →ₐ[R] T) (φ : B →ₐ[R] C) (h : ∀ s : S, (f s).val y = s.val x) :
    (T.tensorEval C y).comp (Algebra.TensorProduct.map f φ) = φ.comp (S.tensorEval B x) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro s b
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    tensorEval_tmul, h, map_smul]

/-- Applying a coefficient-algebra map before evaluating a tensor is the same as applying it
to the value of the original tensor. -/
theorem tensorEval_comp_map_coeff (φ : B →ₐ[R] C) (x : X) :
    (S.tensorEval C x).comp (Algebra.TensorProduct.map (.id R S) φ) =
      φ.comp (S.tensorEval B x) :=
  S.tensorEval_comp_map (.id R S) φ fun _ ↦ rfl

/-- After pulling back functions along `g : Y → X` and applying a coefficient-algebra map `φ`,
evaluation at `y` equals evaluation at `g y` followed by `φ`. -/
theorem tensorEval_comp_map_precomp (T : Subalgebra R (Y → R)) (g : Y → X)
    (h : ∀ f : S, (fun y ↦ f.val (g y)) ∈ T) (φ : B →ₐ[R] C) (y : Y) :
    (T.tensorEval C y).comp (Algebra.TensorProduct.map (S.functionPrecomp T g h) φ) =
      φ.comp (S.tensorEval B (g y)) :=
  S.tensorEval_comp_map (S.functionPrecomp T g h) φ fun _ ↦ rfl

variable {ι : Type*} [Finite ι]

/-- The base change of a finite `R`-basis of `B` gives an `S`-linear equivalence from
`S ⊗[R] B` to the families of functions in `S` indexed by the coefficient basis. -/
def tensorFunctionCoords (basis : Module.Basis ι R B) : S ⊗[R] B ≃ₗ[S] (ι → S) :=
  (basis.baseChange S).equivFun

@[simp]
theorem tensorFunctionCoords_tmul (basis : Module.Basis ι R B) (f : S) (b : B) (i : ι) :
    S.tensorFunctionCoords basis (f ⊗ₜ[R] b) i = basis.repr b i • f := by
  simp [tensorFunctionCoords]

/-- The inverse coordinate equivalence tensors each function with its coefficient basis vector,
then sums the resulting tensors. -/
theorem tensorFunctionCoords_symm_apply [Fintype ι] (basis : Module.Basis ι R B) (c : ι → S) :
    (S.tensorFunctionCoords basis).symm c = ∑ i, c i ⊗ₜ[R] basis i := by
  simp only [tensorFunctionCoords, Module.Basis.equivFun_symm_apply, Module.Basis.baseChange_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Reconstruct a tensor by summing its function coefficients tensored with their basis vectors. -/
theorem sum_tensorFunctionCoords [Fintype ι] (basis : Module.Basis ι R B) (z : S ⊗[R] B) :
    (∑ i, S.tensorFunctionCoords basis z i ⊗ₜ[R] basis i) = z := by
  rw [← tensorFunctionCoords_symm_apply, LinearEquiv.symm_apply_apply]

/-- The value of an arbitrary tensor is the linear combination of the coefficient basis vectors
with scalars given by evaluating the tensor's function coefficients. -/
theorem tensorEval_eq_sum [Fintype ι] (basis : Module.Basis ι R B) (z : S ⊗[R] B) (x : X) :
    S.tensorEval B x z = ∑ i, (S.tensorFunctionCoords basis z i).val x • basis i := by
  conv_lhs => rw [← S.sum_tensorFunctionCoords basis z]
  simp only [map_sum, tensorEval_tmul]

/-- Evaluating a tensor's `i`-th function coefficient at `x` yields the `i`-th basis coordinate
of the value of the tensor at `x`. -/
theorem tensorFunctionCoords_apply_eval (basis : Module.Basis ι R B) (z : S ⊗[R] B)
    (x : X) (i : ι) :
    (S.tensorFunctionCoords basis z i).val x = basis.repr (S.tensorEval B x z) i := by
  let := Fintype.ofFinite ι
  rw [S.tensorEval_eq_sum basis z x]
  exact (congrFun (basis.repr_sum_self fun j ↦ (S.tensorFunctionCoords basis z j).val x) i).symm

/-- If the coefficient algebra `B` has a finite `R`-basis, two elements of `S ⊗[R] B`
that evaluate equally at every point of `X` are equal. -/
theorem tensorEval_ext (basis : Module.Basis ι R B) {z w : S ⊗[R] B}
    (h : ∀ x : X, S.tensorEval B x z = S.tensorEval B x w) : z = w := by
  apply (S.tensorFunctionCoords basis).injective
  funext i
  apply Subtype.ext
  funext x
  rw [tensorFunctionCoords_apply_eval, tensorFunctionCoords_apply_eval, h x]

/-- Simultaneous evaluation into the algebra of `B`-valued functions is injective when `B`
has a finite `R`-basis. No finiteness assumption on the point type `X` is needed. -/
theorem tensorEvalPi_injective (basis : Module.Basis ι R B) :
    Function.Injective (S.tensorEvalPi B) :=
  fun _ _ h ↦ S.tensorEval_ext basis (congrFun h)

end Subalgebra
