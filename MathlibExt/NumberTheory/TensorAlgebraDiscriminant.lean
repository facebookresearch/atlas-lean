/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# The discriminant ideal of two tensor factors

In the tensor basis the trace matrix is a Kronecker product: multiplication by a pure
tensor is the tensor product of the two multiplication operators. The determinant then
puts the rank of each algebra in the exponent of the other discriminant.

## References

* Brian Conrad, Math 248A, *Existence of discriminant ideal*, Theorem 3.6, pp. 6–7,
  <https://math.stanford.edu/~conrad/248APage/handouts/discexist.pdf>.
-/

namespace MathlibExt.NumberTheory

open scoped TensorProduct Kronecker
open Module Algebra

/-- **The discriminant ideal of a tensor product uses the opposite ranks as exponents.**
For finite free commutative algebras over a Noetherian domain, the discriminant ideal
of the tensor algebra is the product of the factor discriminant ideals, each raised to
the rank of the other algebra. No nondegeneracy of the trace forms is needed.

Source: Brian Conrad, Math 248A, *Existence of discriminant ideal*, Theorem 3.6, pp. 6–7,
<https://math.stanford.edu/~conrad/248APage/handouts/discexist.pdf>. This is the finite-free
case computed in the proof; the argument below also works over any commutative base ring. -/
public theorem tensor_algebra_discriminant {R A B ι κ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : Basis ι R A) (b : Basis κ R B) :
    Ideal.span {discr R (a.tensorProduct b)} =
      Ideal.span {discr R a} ^ Fintype.card κ * Ideal.span {discr R b} ^ Fintype.card ι := by
  classical
  let := Module.Free.of_basis a; let := Module.Free.of_basis b
  let := Module.Finite.of_basis a; let := Module.Finite.of_basis b
  have tr (x : A) (y : B) : trace R (A ⊗[R] B) (x ⊗ₜ[R] y) = trace R A x * trace R B y := by
    rw [trace_apply, trace_apply, trace_apply, ← LinearMap.trace_tensorProduct']
    congr 1; ext u v
    change (x ⊗ₜ[R] y) * (u ⊗ₜ[R] v) = _
    simp
  have E : traceMatrix R (a.tensorProduct b) = traceMatrix R a ⊗ₖ traceMatrix R b := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [Matrix.kroneckerMap_apply,traceMatrix_apply,traceForm_apply,
      Basis.tensorProduct_apply,Algebra.TensorProduct.tmul_mul_tmul,tr]
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
  simp only [discr_def,E,Matrix.det_kronecker]

end MathlibExt.NumberTheory
