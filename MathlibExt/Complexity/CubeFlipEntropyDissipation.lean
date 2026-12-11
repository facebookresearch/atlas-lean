/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Finite cube entropy dissipates at a rate given by logarithmic edge differences.**
For a positive score $f$ and nonnegative coordinate rates $a_i$, set
$Lf(x)=\sum_i a_i(f(x^{(i)})-f(x))$. Along $f+hLf$ at zero, the negative entropy derivative
is one half the mean weighted sum of $(f(x)-f(x^{(i)}))(\log f(x)-\log f(x^{(i)}))$.
It vanishes exactly when every edge having positive rate has identical endpoint values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49, p. 320, gives entropy of a nonnegative score;
Definition 2.40, p. 53, describes independent cube noise. The instantaneous entropy derivative
for weighted single-coordinate flip rates, the logarithmic edge sum and its equality criterion
are proved here. -/
theorem cube_flip_entropy_dissipation {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, 0 < f x)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let L := fun x => ∑ i,a i*(f (flipCoord x i)-f x)
    let q := fun (h : ℝ) x => f x+h*L x
    let E := fun h => (𝔼 x,q h x*log (q h x))-(𝔼 x,q h x)*log (𝔼 x,q h x)
    let d := fun i x => (f x-f (flipCoord x i))*(log (f x)-log (f (flipCoord x i)))
    let R := (∑ i,a i*(𝔼 x,d i x))/2
    HasDerivAt E (-R) 0 ∧ 0 ≤ R ∧ (R=0 ↔ ∀ i, 0 < a i → ∀ x, f (flipCoord x i)=f x) := by
  classical
  intro L q E d R
  have zero : (𝔼 x,L x)=0 := by
    dsimp only [L]; rw [expect_sum_comm]
    simp_rw [←mul_expect,expect_sub_distrib,expect_comp_flipCoord]; simp
  have mean h : (𝔼 x,q h x)=(𝔼 x,f x) := by
    dsimp only [q]; rw [expect_add_distrib,←mul_expect,zero]; ring
  have localD x : HasDerivAt (fun h => q h x*log (q h x)) (L x*(log (f x)+1)) 0 := by
    have hq : HasDerivAt (fun h => q h x) (L x) 0 := by
      simpa [q] using ((hasDerivAt_id (0:ℝ)).mul_const (L x)).const_add (f x)
    have at0 : q 0 x=f x := by simp [q]
    apply (hq.mul (hq.log (at0 ▸ (hf x).ne'))).congr_deriv; rw [at0]; field_simp [(hf x).ne']
  have dl : (𝔼 x,L x*(log (f x)+1)) = -R := by
    simp_rw [mul_add,mul_one,expect_add_distrib,zero,add_zero]; dsimp only [L,R]
    simp_rw [sum_mul,expect_sum_comm]
    have term i : (𝔼 x,a i*(f (flipCoord x i)-f x)*log (f x)) = -(a i*(𝔼 x,d i x))/2 := by
      let g := fun x => (f (flipCoord x i)-f x)*log (f x)
      have e x : g x+g (flipCoord x i)= -d i x := by dsimp [g,d]; rw [flipCoord_flipCoord]; ring
      have h : (𝔼 x,g x)+(𝔼 x,g x)= -(𝔼 x,d i x) := by
        conv_lhs => rhs; rw [←expect_comp_flipCoord g i]
        rw [←expect_add_distrib]; simp_rw [e,expect_neg_distrib]
      simp_rw [mul_assoc,←mul_expect]; change a i*(𝔼 x,g x)=_; linarith only [congrArg (a i * ·) h]
    simp_rw [term,←sum_div,sum_neg_distrib]; ring
  refine ⟨?_,?_,?_⟩
  · dsimp only [E]; simp_rw [mean]; rw [←dl]; simp_rw [expect_eq_sum_div_two_pow]
    exact (((HasDerivAt.fun_sum fun x _ => localD x).div_const _).sub_const _).congr_deriv (by ring)
  · dsimp only [R]; apply div_nonneg _ (by norm_num); apply sum_nonneg; intro i _
    apply mul_nonneg (ha i); rw [expect_eq_sum_div_two_pow]; apply div_nonneg _ (by positivity)
    apply sum_nonneg; intro x _; dsimp only [d]
    rcases le_total (f x) (f (flipCoord x i)) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log (hf x) h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (hf _) h))
  · have nn i x : 0 ≤ d i x := by
      dsimp only [d]; rcases le_total (f x) (f (flipCoord x i)) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (log_le_log (hf _) h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (hf _) h))
    have en i : 0 ≤ 𝔼 x,d i x := by
      rw [expect_eq_sum_div_two_pow]
      exact div_nonneg (sum_nonneg fun x _ => nn i x) (by positivity)
    dsimp only [R]; rw [div_eq_zero_iff]; norm_num only at *
    simp only [or_false]
    rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (ha i) (en i)]
    constructor
    · intro z i pos x; have h := (mul_eq_zero.mp (z i (mem_univ _))).resolve_left pos.ne'
      rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at h
      have v := (sum_eq_zero_iff_of_nonneg fun x _ => nn i x).mp
        (h.resolve_right (by positivity)) x (mem_univ _)
      rcases mul_eq_zero.mp v with e|e
      · exact (sub_eq_zero.mp e).symm
      · exact (log_injOn_pos (hf _) (hf _) (sub_eq_zero.mp e)).symm
    · intro h i _; by_cases z : a i=0
      · simp [z]
      · simp [d,h i (lt_of_le_of_ne (ha i) (Ne.symm z))]

end BooleanCube
