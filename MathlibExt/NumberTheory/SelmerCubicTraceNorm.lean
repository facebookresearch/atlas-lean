/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trace and norm in the cubic field defined by the third Selmer polynomial

In the basis $1,\gamma,\gamma^2$, multiplication by $\gamma$ is given by the companion
matrix of its minimal polynomial. The trace and determinant of the matrix of multiplication
by an arbitrary element give its field trace and norm.

## References

* K. Conrad, *Trace and Norm, II*, Examples 2.2 and 3.2, pp. 2 and 4,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/tracenorm2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Matrix

private lemma matrix_forms (d : ℕ) (hd : d = 3) (M : Matrix (Fin d) (Fin d) ℚ)
    (hM : ∀ i j, M i j = if (j : ℕ) + 1 = d then
      -((X ^ 3 - X - 1 : ℚ[X]).coeff (i : ℕ)) else if (i : ℕ) = j + 1 then 1 else 0)
    (a b c : ℚ) :
    let A := a • (1 : Matrix (Fin d) (Fin d) ℚ) + b • M + c • M ^ 2
    A.trace = 3 * a + 2 * c ∧ A.det =
      a^3 + b^3 + c^3 + 2*a^2*c + a*c^2 - a*b^2 - b*c^2 - 3*a*b*c := by
  subst d
  have h : M = !![0,0,1; 1,0,1; 0,1,0] := by
    ext i j
    rw [hM]
    fin_cases i <;> fin_cases j <;> norm_num [coeff_X_pow, coeff_X, coeff_sub, coeff_one]
  rw [h]; dsimp only
  constructor <;> simp [Matrix.trace, Matrix.det_fin_three, Matrix.diag, Fin.sum_univ_succ,
    pow_two] <;> ring

/-- **Trace and norm forms in a cubic field.**
Let $K=\mathbb Q[X]/(X^3-X-1)$, a field, and let $\gamma$ be the class of $X$ in $K$.
For rational numbers $a,b,c$, put $u=a+b\gamma+c\gamma^2$. Its field trace to the rationals
is $3a+2c$, and its field norm is $a^3+b^3+c^3+2a^2c+ac^2-ab^2-bc^2-3abc$.

Source: K. Conrad, *Trace and Norm, II*, Examples 2.2 and 3.2, pp. 2 and 4,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/tracenorm2.pdf>. -/
public theorem selmer_cubic_trace_norm (a b c : ℚ) :
    let f := (X ^ 3 - X - 1 : ℚ[X])
    let γ := AdjoinRoot.root f
    let u := a • (1 : AdjoinRoot f) + b • γ + c • γ^2
    Algebra.trace ℚ _ u = 3*a + 2*c ∧ Algebra.norm ℚ u =
      a^3 + b^3 + c^3 + 2*a^2*c + a*c^2 - a*b^2 - b*c^2 - 3*a*b*c := by
  intro f γ u
  have hirr : Irreducible f := X_pow_sub_X_sub_one_irreducible_rat (by decide : 3 ≠ 1)
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hd : pb.dim = 3 := by change f.natDegree = 3; dsimp [f]; compute_degree!
  have hm : f.Monic := by dsimp [f]; monicity!
  have hmin : pb.minpolyGen = f := by
    rw [PowerBasis.minpolyGen_eq]; exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
  let M := Algebra.leftMulMatrix pb.basis pb.gen
  have H := matrix_forms pb.dim hd M (fun i j ↦ by
    change (Algebra.leftMulMatrix pb.basis pb.gen) i j = _
    rw [pb.leftMulMatrix,hmin]; rfl) a b c
  rw [Algebra.trace_eq_matrix_trace pb.basis, Algebra.norm_eq_matrix_det pb.basis]
  have hg : pb.gen = γ := AdjoinRoot.powerBasis_gen _
  simpa only [M, hg, u, map_add, map_smul, map_pow, map_one] using H

end MathlibExt.NumberTheory
