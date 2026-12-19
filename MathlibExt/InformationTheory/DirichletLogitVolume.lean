/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Matrix Real Finset

/-- **The reference-logit softmax Jacobian absorbs the inverse-mass factors of Dirichlet weights.**
Let $I$ be a finite type. Use one reference category of logit zero and real logits $z_i$ for
$i\in I$. Put $Z=1+\sum_i e^{z_i}$, $p_i=e^{z_i}/Z$ and $p_0=1/Z$. Let $J$ be the matrix of
partial derivatives $\partial p_i/\partial z_j$ for $i,j\in I$, taken at $z$. Then
$\det J=p_0\prod_i p_i$, and for all real exponents $\alpha_i$ and $a$ (real powers of the
positive numbers $p_0,p_i$),
$\det J\cdot p_0^{a-1}\prod_i p_i^{\alpha_i-1}=p_0^{a}\prod_i p_i^{\alpha_i}$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), online version 7.2, fourth printing (March 28, 2005), §23.5, the
softmax-basis paragraph, (23.30)–(23.34), pp. 316–317, gives the Dirichlet density in the
softmax basis with centered logits. Y. Polyanskiy and Y. Wu, *Information Theory: From Coding
to Learning*, author edition of August 16, 2024, §13.4, (13.16), p. 250,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, gives the Dirichlet density
in simplex coordinates for positive shapes. D. J. C. MacKay, *Choice of basis for Laplace
approximation*, Machine Learning 33(1) (1998), §2, (10) and (13), and Appendix A, (34)–(37)
(not read; unverified), gives the softmax Jacobian entries and the reduced Jacobian
determinant (the number of categories times the product of all the probabilities, for the
chart with a fixed logit sum), and notes that the $-1$ exponents of the Dirichlet density
disappear in the softmax basis. The statement here uses the chart with the reference logit fixed
at $0$, where the same computation gives $p_0\prod_i p_i$, and allows arbitrary real exponents.
-/
public theorem dirichlet_logit_volume {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℝ)
    (α : I → ℝ) (a : ℝ) :
    let Z := fun (v : I → ℝ) => 1 + ∑ i, exp (v i)
    let p := fun v i => exp (v i) / Z v
    let r := 1 / Z z
    let J := of fun i j => deriv (fun t : ℝ => p (fun k => z k + if k = j then t else 0) i) 0
    J.det = r * ∏ i, p z i ∧
      J.det * (r ^ (a - 1) * ∏ i, p z i ^ (α i - 1)) = r ^ a * ∏ i, p z i ^ α i := by
  classical
  intro Z p r J
  have zpos v : 0 < Z v := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (exp_pos _).le)
  have pp i : 0 < p z i := div_pos (exp_pos _) (zpos _)
  have deform i j : HasDerivAt (fun t : ℝ => exp (z i + if i=j then t else 0))
      (if i=j then exp (z i) else 0) 0 := by
    by_cases e : i=j
    · simpa [e] using (((hasDerivAt_id (0:ℝ)).const_add (z j)).exp)
    · simp [e,hasDerivAt_const]
  have dj i j : J i j = p z i*((if i=j then 1 else 0)-p z j) := by
    have den := (HasDerivAt.fun_sum (u := univ) (fun k _ => deform k j)).const_add 1
    have num := deform i j
    have dd : HasDerivAt (fun t => Z (fun k => z k+if k=j then t else 0)) (exp (z j)) 0 := by
      simpa [Z] using den
    have nn := num.div dd (by simpa using (zpos z).ne')
    change deriv (fun t : ℝ => exp (z i+if i=j then t else 0)/
      Z (fun k => z k+if k=j then t else 0)) 0 = _
    change HasDerivAt (fun t : ℝ => exp (z i+if i=j then t else 0)/
      Z (fun k => z k+if k=j then t else 0)) _ 0 at nn
    rw [nn.deriv]; simp only [ite_self,add_zero]; dsimp [p]; split <;> rename_i e
    · subst i; field_simp [(zpos z).ne']
    · field_simp [(zpos z).ne']; ring
  let U := replicateCol Unit (fun _ : I => (1:ℝ)); let V := replicateRow Unit (p z)
  have fac : J=diagonal (p z)*(1-U*V) := by
    ext i j; rw [dj,diagonal_mul,Matrix.sub_apply,Matrix.one_apply]; simp [U,V,Matrix.mul_apply]
  have small : (1-V*U).det=r := by
    rw [Matrix.det_unique]
    simp [U,V,Matrix.mul_apply,p,r,← sum_div]
    dsimp only [Z]
    field_simp [(zpos z).ne']
    ring
  have det : J.det = r * ∏ i, p z i := by
    rw [fac,det_mul,det_diagonal,det_one_sub_mul_comm,small,mul_comm]
  refine ⟨det,?_⟩; rw [det]
  have pr : 0<r := one_div_pos.mpr (zpos _)
  simp_rw [rpow_sub_one pr.ne',rpow_sub_one (pp _).ne',prod_div_distrib]
  field_simp [pr.ne',(prod_pos fun i _ => pp i).ne']

end InformationTheory
