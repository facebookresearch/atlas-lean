/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.ClassSetHecke
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The signed trace discriminant of four quaternions

Use the ordinary product in the reduced-trace Gram matrix, not the product with a
conjugate. In the standard symbol basis its determinant is negative a square. A change
of basis and the coordinate determinant of the trace of a commutator give the same
identity for any three quaternions adjoined to the scalar one.

## References

* J. Voight, *Quaternion Algebras*, v1.0.7u, Example 15.2.10, p. 236, and the proof of
  Lemma 15.4.7, p. 239, <https://jvoight.github.io/quat-book.pdf>.
-/

namespace QuaternionAlgebra

open Matrix
open scoped Quaternion

/-- **Signed trace discriminant of a quaternion triple.**
Over a commutative ring $R$, take the symbol algebra with $i^2=a$, $j^2=b$, $ij=-ji$,
where $a,b$ lie in $R$. For $x,y,z$ in this algebra put $v=(1,x,y,z)$. The determinant
of the matrix with entries $\operatorname{trd}(v_r v_s)$ is minus the square of
$\operatorname{trd}((xy-yx)z)$, where the reduced trace is twice the scalar coordinate.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Lemma 15.4.7, p. 239,
<https://jvoight.github.io/quat-book.pdf>. The polynomial identity over a commutative
coefficient ring is derived here from the signed field identity in the proof. -/
public theorem det_trd_triple {R : Type*} [CommRing R] {a b : R} (x y z : ℍ[R,a,b]) :
    let v := ![(1 : ℍ[R,a,b]),x,y,z]
    (Matrix.of fun i j ↦ trd (v i * v j)).det = -(trd ((x*y-y*x)*z))^2 := by
  intro v
  let C : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i ↦ equivTuple a 0 b (v i)
  let d : Fin 4 → R := ![2,2*a,2*b,-2*a*b]
  have hG : (Matrix.of fun i j ↦ trd (v i * v j)) = C * diagonal d * C.transpose := by
    ext i j
    simp [C,d,Matrix.mul_apply,Fin.sum_univ_succ,trd,QuaternionAlgebra.re_mul,Function.swap]; ring
  let B := !![x.imI,x.imJ,x.imK; y.imI,y.imJ,y.imK; z.imI,z.imJ,z.imK]
  have hd : C.det = B.det := by
    rw [det_succ_row_zero]
    simp [C,v,Fin.sum_univ_succ,B,Matrix.det_fin_three,Matrix.submatrix_apply]
  have hm : trd ((x*y-y*x)*z) = -(4*a*b) * B.det := by
    simp [trd,QuaternionAlgebra.re_mul,QuaternionAlgebra.imI_mul,QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul,B,Matrix.det_fin_three]; ring
  rw [hG,det_mul,det_mul,det_transpose,hd,det_diagonal,hm]
  simp [d,Fin.prod_univ_succ]; ring

/-- **Trace discriminant in the standard symbol basis.**
For parameters $a,b$ in a commutative ring $R$, the ordinary reduced-trace Gram determinant
on $1,i,j,ij$ in the algebra $i^2=a$, $j^2=b$, $ij=-ji$ equals $-(4ab)^2$.

Source: J. Voight, *Quaternion Algebras*, v1.0.7u, Example 15.2.10, p. 236,
<https://jvoight.github.io/quat-book.pdf>. The commutative-ring version is derived here. -/
public theorem det_trd_standard {R : Type*} [CommRing R] (a b : R) :
    let v := ![(1 : ℍ[R,a,b]),⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
    (Matrix.of fun i j ↦ trd (v i * v j)).det = -(4*a*b)^2 := by
  intro v; rw [det_trd_triple]; simp [trd,QuaternionAlgebra.mk_mul_mk]; ring

end QuaternionAlgebra
