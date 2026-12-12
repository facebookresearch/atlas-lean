/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Center

/-!
# Potentials of exponentially weighted linear fields

Multiplying a linear field by the radial weight $e^{\|x\|^2}$ preserves exactness only for
scalar multiples of the identity. For example, unequal stretches along the two coordinate
axes give a nonexact weighted field, although the unweighted diagonal field is a gradient.
-/

public section

open Real
open scoped RealInnerProductSpace ContDiff

namespace ExponentialFieldRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A potential for the radial exponential differential.**
For a real inner product space $E$ and $a\in\mathbb R$, the function
$P(x)=(a/2)e^{\|x\|^2}$ is smooth on $E$ and its differential at $x$ sends $v$ to
$a e^{\|x\|^2}\langle x,v\rangle$.

Source: finding a planar potential in the case $a=1$ is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.1, p. 89. The
explicit potential, smoothness and extension to real inner product spaces are derived here. -/
theorem radial_potential (a : ℝ) :
    ContDiff ℝ ∞ (fun x : E => (a / 2) * exp (‖x‖ ^ 2)) ∧
      ∀ x : E, HasFDerivAt (fun y : E => (a / 2) * exp (‖y‖ ^ 2))
        ((a * exp (‖x‖ ^ 2)) • innerSL ℝ x) x := by
  refine ⟨contDiff_const.mul ((contDiff_id.norm_sq ℝ).exp), fun x => ?_⟩
  apply (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.exp).const_mul (a / 2)).congr_fderiv
  ext v; simp [two_smul, smul_apply]; ring

private theorem scalar_derivative {A : E →L[ℝ] E} {a : ℝ} (ha : ∀ y, A y = a • y) (x : E) :
    HasFDerivAt (fun y : E => (a / 2) * exp (‖y‖ ^ 2)) (exp (‖x‖ ^ 2) • innerSL ℝ (A x)) x := by
  apply ((radial_potential a).2 x).congr_fderiv
  ext v; rw [ha]; simp [smul_apply]; ring

private theorem symmetry {A : E →L[ℝ] E} {F : E → ℝ}
    (hF : ∀ x, HasFDerivAt F (exp (‖x‖ ^ 2) • innerSL ℝ (A x)) x) (x v w : E) :
    ⟪A v, w⟫ + 2 * ⟪x, v⟫ * ⟪A x, w⟫ =
      ⟪A w, v⟫ + 2 * ⟪x, w⟫ * ⟪A x, v⟫ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hD := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.exp).smul B.hasFDerivAt
  have H := second_derivative_symmetric hF hD v w
  apply mul_left_cancel₀ (exp_ne_zero (‖x‖ ^ 2))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, B,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul, smul_eq_mul] at H
  linarith only [H]

/-- **Exactness forces a weighted linear field to be radial.**
For a continuous linear endomorphism $A$ of a real inner product space $E$, the one-form
$v\mapsto e^{\|x\|^2}\langle Ax,v\rangle$ has a real potential on all of $E$ if and only
if there is a scalar $a$ with $Ax=ax$ for every $x$. No finite dimension or completeness is
required.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.1, p. 89, asks for one potential when $A$ is the planar identity. The classification for
arbitrary continuous linear $A$ is derived here. -/
theorem exact_iff_scalar (A : E →L[ℝ] E) :
    (∃ F : E → ℝ, ∀ x, HasFDerivAt F (exp (‖x‖ ^ 2) • innerSL ℝ (A x)) x) ↔
      ∃ a : ℝ, ∀ x : E, A x = a • x := by
  constructor
  · rintro ⟨F, hF⟩
    have self (v w : E) : ⟪A v, w⟫ = ⟪A w, v⟫ := by simpa using symmetry hF 0 v w
    have dep (x : E) : ⟪x, x⟫ • A x = ⟪A x, x⟫ • x := by
      apply ext_inner_right ℝ; intro w; rw [real_inner_smul_left, real_inner_smul_left]
      linarith only [symmetry hF x x w, self x w]
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := A.toLinearMap) (fun x h => by
        by_cases hx : x = 0
        · subst x; exact h.ne_zero 0 rfl
        have he : (-⟪A x, x⟫) • x + ⟪x, x⟫ • A x = 0 := by rw [dep, neg_smul, neg_add_cancel]
        exact (real_inner_self_pos.mpr hx).ne' (h.eq_zero_of_pair he).2)
    exact ⟨a, fun x => LinearMap.congr_fun ha x⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, scalar_derivative ha⟩

/-- **All potentials of an exponentially weighted linear field.**
Let $A$ be a continuous linear endomorphism of a real inner product space and $F$ a real
function there. Its differential at every $x$ is $v\mapsto e^{\|x\|^2}\langle Ax,v\rangle$
if and only if there are constants $a,b$ such that $Ax=ax$ and $F(x)=(a/2)e^{\|x\|^2}+b$
for every $x$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.1, p. 89, poses the identity-field potential problem in the plane. The classification of
all fields and potentials, including the additive constant, is derived here. -/
theorem potentials_iff (A : E →L[ℝ] E) (F : E → ℝ) :
    (∀ x, HasFDerivAt F (exp (‖x‖ ^ 2) • innerSL ℝ (A x)) x) ↔
      ∃ a b : ℝ, (∀ x : E, A x = a • x) ∧ ∀ x, F x = (a / 2) * exp (‖x‖ ^ 2) + b := by
  constructor
  · intro hF
    obtain ⟨a, ha⟩ := (exact_iff_scalar A).mp ⟨F, hF⟩
    let P (x : E) := (a / 2) * exp (‖x‖ ^ 2)
    have hp (x : E) : HasFDerivAt P (exp (‖x‖ ^ 2) • innerSL ℝ (A x)) x := scalar_derivative ha x
    have h0 (x : E) : HasFDerivAt (F - P) (0 : E →L[ℝ] ℝ) x := by simpa using (hF x).sub (hp x)
    refine ⟨a, (F - P) 0, ha, fun x => ?_⟩
    have H := is_const_of_fderiv_eq_zero (fun x => (h0 x).differentiableAt)
      (fun x => (h0 x).fderiv) x 0
    change F x - P x = _ at H; change F x = P x + _; linarith
  · rintro ⟨a, b, ha, he⟩; rw [funext he]; intro x
    exact (scalar_derivative ha x).add_const b

end ExponentialFieldRigidity
