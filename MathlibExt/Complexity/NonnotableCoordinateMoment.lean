/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability

/-- **Local noise bound for a coordinate below the notability threshold.**
Fix an input of a finite product test and let $a_S$ be the value of its orthogonal
component on coordinate set $S$ there. Suppose the sum of $a_S^2$ over $S$ containing
$i$ is at most a nonnegative threshold $\tau$. Keep just those components, damp each
by $(2/5)^{|S|}$, and attach independent fair coordinate signs to form the score $h$.
Then $\|T_{1/\sqrt3} h\|_2^2\le\tau^{1/3}\,\mathbb E|h|^{4/3}$ on the sign cube.
The estimate only uses the indicated real component values at the fixed input.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Lemma 10.48, p. 309; equation (10.10), p. 298. The lemma treats the local
coefficients of a function in the notability argument; the estimate for arbitrary real
coefficients subject only to the indicated energy bound is proved here. -/
theorem nonnotable_coordinate_moment {n : ℕ} (a : Finset (Fin n) → ℝ) (i : Fin n) (τ : ℝ)
    (small : (∑ S with i ∈ S, a S ^ 2) ≤ τ) :
    let c := fun S : Finset (Fin n) => if i ∈ S then (2/5 : ℝ)^S.card*a S else 0
    let h := fun x : BoolCube n => ∑ S, c S * cubeChi n S x
    bnt_qnorm 2 (boolNoiseOp (sqrt (1/3)) h)^2 ≤ τ^(1/3 : ℝ) * bnt_qnormPow (4/3) h := by
  classical
  intro c h
  have sq : bnt_qnorm 2 h^2 ≤ τ := by
    rw [bnt_qnorm_two_sq,expect_sq_eq_sum_boolFourierCoeff_sq]
    simp only [h,boolFourierCoeff_sum_mul_cubeChi]; apply LE.le.trans _ small
    rw [sum_filter]; apply sum_le_sum; intro S _; by_cases inside : i∈S
    · simp only [c,ite_eq_left inside,mul_pow]
      have bound : ((2/5:ℝ)^S.card)^2≤1 :=
        pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact mul_le_of_le_one_left (sq_nonneg _) bound
    · simp [c,inside]
  have hc := hypercontractivity_theorem h (p := 4/3) (q := 2) (ρ := sqrt (1/3))
    (by norm_num) (by norm_num) (sqrt_nonneg _) (by norm_num)
  let b := bnt_qnorm (4/3) h
  have bp : 0≤b := bnt_qnorm_nonneg _ _
  have mono : b ≤ bnt_qnorm 2 h := by
    have J := Real.rpow_arith_mean_le_arith_mean_rpow univ
      (fun _ : BoolCube n => (Fintype.card (BoolCube n):ℝ)⁻¹) (fun x => |h x|^(4/3:ℝ))
      (by intros; positivity) (by simp) (fun _ _ => by positivity) (p := 3/2) (by norm_num)
    simp only [← mul_sum, ← rpow_mul (abs_nonneg _)] at J
    norm_num at J
    apply (sq_le_sq₀ bp (bnt_qnorm_nonneg _ _)).mp; rw [bnt_qnorm_two_sq]
    change (bnt_qnormPow (4/3) h ^ (1/(4/3):ℝ)) ^ (2:ℕ) ≤ _
    rw [← rpow_mul_natCast (bnt_qnormPow_nonneg _ _)]; norm_num
    simpa [bnt_qnormPow,bnt_uexp_eq_expect,Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using J
  have up := (sq_le_sq₀ bp (bnt_qnorm_nonneg _ _)).mpr mono
  have fac : b^2=(b^2)^(1/3:ℝ)*b^(4/3:ℝ) := by
    rw [← rpow_natCast_mul bp, ← rpow_add_of_nonneg bp (by norm_num) (by norm_num)]; norm_num
  calc _ ≤ b^2 := (sq_le_sq₀ (bnt_qnorm_nonneg _ _) bp).mpr hc
       _ = _ := fac
       _ ≤ _ := by
         rw [show b^(4/3:ℝ)=bnt_qnormPow (4/3) h from bnt_qnorm_rpow_self (by norm_num) h]
         exact mul_le_mul_of_nonneg_right (rpow_le_rpow (sq_nonneg _) (up.trans sq) (by norm_num))
           (bnt_qnormPow_nonneg _ _)

end BooleanCube
