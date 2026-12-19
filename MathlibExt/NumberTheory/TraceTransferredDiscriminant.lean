/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Discriminant of a form transferred by trace

On the tower basis, the transferred Gram matrix factors into a direct sum of trace
matrices and the matrix of the original form viewed over the smaller ring. Taking
determinants contributes a power of the algebra discriminant and a norm, respectively.

## References

* Brian Conrad, Math 248A, *Transitivity of discriminants*, pp. 1–2,
  <https://math.stanford.edu/~conrad/248APage/handouts/transdisc.pdf>.
-/

namespace MathlibExt.NumberTheory

open Module Algebra Matrix
open scoped Kronecker

/-- **Trace transfer multiplies the norm of the discriminant by an algebra discriminant power.**
For a finite free algebra $B/A$ with basis $b$, a $B$-module $M$ with finite basis $c$ of
size $r$, and any $B$-bilinear form $h$ on $M$ (not necessarily symmetric or nondegenerate),
let $G$ be the Gram matrix of $\mathrm{Tr}_{B/A}\circ h$ in the $A$-basis $(b_k c_i)$ of $M$
and $H$ the Gram matrix of $h$ in $c$. Then
$(\det G) = (\mathrm{disc}_{B/A}(b))^r \cdot (N_{B/A}(\det H))$ as ideals of $A$.

Source: Brian Conrad, Math 248A, *Transitivity of discriminants*, pp. 1–2,
<https://math.stanford.edu/~conrad/248APage/handouts/transdisc.pdf> (stated there for
symmetric forms on modules of positive rank; the general case is derived here). -/
public theorem trace_transferred_discriminant {A B M ι κ : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι A B) (c : Basis κ B M) (h : M →ₗ[B] M →ₗ[B] B) :
    let u := b.smulTower' c
    let H : Matrix κ κ B := fun i j ↦ h (c i) (c j)
    let G : Matrix (κ × ι) (κ × ι) A := fun i j ↦ trace A B (h (u i) (u j))
    Ideal.span {G.det} = Ideal.span {discr A b} ^ Fintype.card κ *
      Ideal.span {norm A H.det} := by
  classical
  intro u H G
  let T := traceMatrix A b
  let L := (H.map (Algebra.leftMulMatrix b)).comp κ κ ι ι A
  have factor : G = ((1 : Matrix κ κ A) ⊗ₖ T) * L := by
    ext ⟨i,k⟩ ⟨j,l⟩
    have e := congrFun (traceMatrix_of_basis_mulVec b (H i j * b l)) k
    simp only [G,u,Basis.smulTower'_apply]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change trace A B _ = ∑ x, T k x * Algebra.leftMulMatrix b (H i j) x l
    simpa only [Algebra.leftMulMatrix_eq_repr_mul,T,Matrix.mulVec, dotProduct,
      Basis.equivFun_apply,mul_comm,mul_left_comm,mul_assoc] using e.symm
  have detL : L.det=norm A H.det := by
    rw [Algebra.norm_eq_matrix_det b]
    exact (Matrix.det_det H (Algebra.leftMulMatrix b).toRingHom).symm
  rw [factor,Matrix.det_mul,Matrix.det_kronecker,Matrix.det_one,one_pow,one_mul,detL,
    Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]; rfl

end MathlibExt.NumberTheory
