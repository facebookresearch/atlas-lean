/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset
open scoped BigOperators

/-- **Volume limits the centroid and first Fourier weight of a cube set.**
Let $A$ be a nonempty set of $n$-bit words of relative size $\alpha$. For each coordinate
let $c_i$ be its mean sign on a uniform member of $A$. The sum of the $c_i^2$, the squared
Euclidean distance of the centroid from the origin, is at most $2\ln(1/\alpha)$. The
first-level Fourier weight of the indicator of $A$ equals $\alpha^2\sum_i c_i^2$ and
is therefore at most $2\alpha^2\ln(1/\alpha)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition: Level-1 Inequality and Remark 5.28, p. 126, for the sharp indicator
bound with natural logarithm when $\alpha \le 1/2$; Exercise 9.18(b), p. 273, for the sharp
indicator bound at every volume (not read; unverified). Exercise 5.42, p. 139, asks for the
order of the centroid bound when $\alpha \le 1/2$; the explicit constant $2\ln(1/\alpha)$,
the centroid bound at every volume and the identity for the first-level weight are derived
here. -/
theorem small_cube_centroid {n : ℕ} (A : Finset (BoolCube n)) (nonempty : A.Nonempty) :
    let α := (A.card : ℝ) / 2^n
    let c := fun i => (∑ x ∈ A, cubeVal (x i)) / (A.card : ℝ)
    let f := fun x : BoolCube n => if x ∈ A then (1 : ℝ) else 0
    (∑ i, c i^2) ≤ 2*log (1/α) ∧
      (∑ i, (boolFourierCoeff n f {i})^2) = α^2 * ∑ i, c i^2 ∧
      (∑ i, (boolFourierCoeff n f {i})^2) ≤ 2*α^2*log (1/α) := by
  classical
  intro α c f; let h := (A.card:ℝ)
  have hp : 0<h := by dsimp only [h]; exact_mod_cast nonempty.card_pos
  have tp : (0:ℝ)<2^n := by positivity
  let L (x : BoolCube n) := ∑ i,c i*cubeVal (x i); let W := ∑ i,c i^2
  have avg : (∑ x ∈ A, h⁻¹*L x)=W := by
    dsimp only [L,W]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    simp_rw [← mul_assoc]; rw [← mul_sum]; dsimp only [c,h]; field_simp
  have J := convexOn_exp.map_sum_le (t := A) (w := fun _ => h⁻¹) (p := L)
    (fun _ _ => inv_nonneg.mpr hp.le) (by simp [h,nonempty.card_ne_zero])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,avg,← mul_sum] at J
  have full : (∑ x : BoolCube n,exp (L x)) ≤ 2^n*exp (W/2) := by
    dsimp only [L,W]; simp_rw [exp_sum]; rw [← Fintype.prod_sum (fun i b => exp (c i*cubeVal b))]
    simp_rw [Fintype.sum_bool,cubeVal_true,cubeVal_false,mul_one,mul_neg_one]
    calc
      _ = ∏ i,2*cosh (c i) := by apply prod_congr rfl; intro i _; rw [cosh_eq]; ring
      _ ≤ ∏ i,2*exp (c i^2/2) := by
        exact prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num) (cosh_pos _).le)
          (fun i _ => mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by norm_num))
      _ = _ := by rw [prod_mul_distrib, ← exp_sum, ← sum_div]; simp
  have all := sum_le_sum_of_subset_of_nonneg (s := A) (t := univ) (subset_univ A)
    (fun i _ _ => (exp_pos (L i)).le)
  have H := J.trans (mul_le_mul_of_nonneg_left (all.trans full) (inv_nonneg.mpr hp.le))
  have factor : exp W=exp (W/2)*exp (W/2) := by rw [← exp_add]; congr 1; ring
  rw [factor] at H
  have bound : W≤2*log (1/α) := by
    have E : exp (W/2)≤1/α := by
      have eq : 1/α=h⁻¹*2^n := by dsimp only [α,h]; field_simp
      rw [eq]; rw [← mul_assoc] at H; exact le_of_mul_le_mul_right H (exp_pos _)
    have G := log_le_log (exp_pos _) E; rw [log_exp] at G; linarith only [G]
  have coef i : boolFourierCoeff n f {i}=α*c i := by
    dsimp only [boolFourierCoeff,α,c,f]; rw [card_boolCube]; push_cast
    simp only [cubeChi_singleton,ite_mul,one_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    field_simp
  have weight : (∑ i,(boolFourierCoeff n f {i})^2)=α^2*W := by
    simp_rw [coef,mul_pow]; rw [← mul_sum]
  refine ⟨bound,weight,?_⟩; rw [weight]
  nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg α)]

end BooleanCube
