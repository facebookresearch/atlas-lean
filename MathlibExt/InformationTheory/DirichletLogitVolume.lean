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

/-- **Logit coordinates absorb the inverse-mass factors of a Dirichlet density.**
Use one reference category of logit zero and finitely many other categories with real logits
$z_i$. Normalize the weights $1,e^{z_i}$ to probabilities $p_0,p_i$. The determinant of the
Jacobian of the nonreference probabilities with respect to the free logits is
$p_0\prod_i p_i$. Thus a Dirichlet density proportional to $\prod_j p_j^{\alpha_j-1}$ becomes
proportional to $\prod_j p_j^{\alpha_j}$ in these coordinates. The shapes are positive for
a Dirichlet law; the pointwise density-factor identity also holds for real exponents.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §13.4, (13.16), p. 250, gives the Dirichlet
density in simplex coordinates for positive shapes. The reference-logit Jacobian and the
transformed power identity, including the pointwise real-exponent form, are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here
are this formalization’s own. -/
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
