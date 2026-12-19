/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **The least-squares cut for a uniform sample maximum solves a geometric-sum equation.**
For the maximum of $N$ independent unit uniforms, put one reconstruction value on
either side of a cut. Using the respective conditional means minimizes squared loss
there. The between-bin variance is largest when the first $N$ positive powers of
the cut sum to $N/2$. This cut is unique, and adding another draw moves it strictly
to the right. Neither bin is empty.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.7, p. 45, groups bits into conjunctions. Thresholding a
sample maximum gives such a conjunction. The least-squares cut for two-level reconstruction of a
uniform sample maximum is proved here. -/
theorem power_maximum_quantizer (n : ℕ) :
    let N := n+1; let S := fun (n : ℕ) (t : ℝ) => ∑ i∈range n,t^(i+1)
    let μ : ℝ := N/(N+1:ℝ); let p := fun t : ℝ => t^N
    let low := fun t => μ*t; let high := fun t => μ*(1-t^(N+1))/(1-p t)
    let V := fun t => p t*(1-p t)*(high t-low t)^2
    ∃ z∈Set.Ioo (0:ℝ) 1,2*S N z=N ∧ (∀ t∈Set.Ioo (0:ℝ) 1,
      V t≤V z ∧ (V t=V z ↔ t=z)) ∧ ∀ v∈Set.Ioo (0:ℝ) 1,2*S (N+1) v=N+1 → z<v := by
  intro N S μ p low high V
  have pn : 0<(N:ℝ) := by dsimp [N]; positivity
  have pm : 0<μ := div_pos pn (by positivity)
  have strict (k : ℕ) (hk : 0<k) : StrictMonoOn (S k) (Set.Ici 0) := by
    intro x hx y _ lt; apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk.ne')
    intro i _; exact pow_lt_pow_left₀ lt hx (Nat.succ_ne_zero i)
  have cs : Continuous (S N) := by dsimp only [S]; fun_prop
  have h0 : S N 0=0 := by simp [S]
  have h1 : S N 1=N := by simp [S]
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cs.continuousOn
    (show (N:ℝ)/2∈Set.Icc (S N 0) (S N 1) by rw [h0,h1]; constructor <;> linarith only [pn])
  have z0 : 0<z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith only [eq,h0,pn])
  have z1 : z<1 := lt_of_le_of_ne hz.2 (by rintro rfl; linarith only [eq,h1,pn])
  let f := fun t : ℝ => t^N*(1-t)^2/(1-t^N)
  have pp t (h : t∈Set.Ioo (0:ℝ) 1) : 0<1-t^N :=
    sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (Nat.succ_ne_zero n))
  have form t (ht : t∈Set.Ioo (0:ℝ) 1) : V t=μ^2*f t := by
    dsimp only [V,high,low,p,f]; rw [pow_succ t N]; field_simp [(pp _ ht).ne']; ring
  have deriv t (ht : t∈Set.Ioo (0:ℝ) 1) : HasDerivAt f
      (t^n*(1-t)^2*((N:ℝ)-2*S N t)/(1-t^N)^2) t := by
    have g (x : ℝ) : S N x*(1-x)=x*(1-x^N) := by
      dsimp only [S]; simp_rw [pow_succ x]; rw [←sum_mul]; linear_combination x*geom_sum_mul_neg x N
    have A := (hasDerivAt_id t).pow N
    have B := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 2
    have C := (hasDerivAt_const t (1:ℝ)).sub A
    convert (A.mul B).div C (pp _ ht).ne' using 1
    · funext x; rfl
    · dsimp; change _=(_*(1-t^N)-_)/_; congr 1
      dsimp only [N] at *
      simp only [Nat.add_sub_cancel,Nat.reduceSubDiff,pow_one,mul_one,zero_sub] at *
      rw [pow_succ t n] at *; linear_combination -(2*t^n*(1-t))*g t
  have inc : StrictMonoOn f (Set.Ioc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) _
    · intro t ht; rw [interior_Ioc] at ht; have h : t∈Set.Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans z1⟩
      rw [(deriv t h).deriv]; have l := strict N (Nat.succ_pos n) ht.1.le z0.le ht.2
      have y : 0<(N:ℝ)-2*S N t := by linarith only [eq,l]
      exact div_pos (mul_pos (mul_pos (pow_pos ht.1 _) (sq_pos_of_pos (sub_pos.mpr h.2))) y)
        (sq_pos_of_pos (pp _ h))
    · intro t ht; exact (deriv t ⟨ht.1,ht.2.trans_lt z1⟩).continuousAt.continuousWithinAt
  have dec : StrictAntiOn f (Set.Ico z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico ..) _
    · intro t ht; rw [interior_Ico] at ht; have h : t∈Set.Ioo (0:ℝ) 1 := ⟨z0.trans ht.1,ht.2⟩
      rw [(deriv t h).deriv]; have l := strict N (Nat.succ_pos n) z0.le h.1.le ht.1
      have y : (N:ℝ)-2*S N t<0 := by linarith only [eq,l]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos (pow_pos h.1 _) (sq_pos_of_pos (sub_pos.mpr h.2))) y) (sq_pos_of_pos (pp _ h))
    · intro t ht; exact (deriv t ⟨z0.trans_le ht.1,ht.2⟩).continuousAt.continuousWithinAt
  refine ⟨z,⟨z0,z1⟩,by linarith only [eq],?_,?_⟩
  · intro t ht; rw [form t ht,form z ⟨z0,z1⟩]; rcases lt_trichotomy t z with l|rfl|r
    · have v := mul_lt_mul_of_pos_left (inc ⟨ht.1,l.le⟩ ⟨z0,le_rfl⟩ l) (sq_pos_of_pos pm)
      exact ⟨v.le,iff_of_false v.ne l.ne⟩
    · exact ⟨le_rfl,iff_of_true rfl rfl⟩
    · have v := mul_lt_mul_of_pos_left (dec ⟨le_rfl,z1⟩ ⟨r.le,ht.2⟩ r) (sq_pos_of_pos pm)
      exact ⟨v.le,iff_of_false v.ne r.ne'⟩
  · intro v hv cut; have l : (N:ℝ)*z^(N+1)<S N z := by
      dsimp only [S]; rw [show (N:ℝ)*z^(N+1)=∑ _i∈range N,z^(N+1) by simp]
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero n)); intro i hi
      exact pow_lt_pow_right_of_lt_one₀ z0 z1 (by have := mem_range.mp hi; omega)
    have nz : z^(N+1)<1/2 := by apply (mul_lt_mul_iff_right₀ pn).mp; linarith only [l,eq]
    by_contra! e
    have o := (strict (N+1) (Nat.succ_pos _) : StrictMonoOn _ _).monotoneOn hv.1.le z0.le e
    have expand t : S (N+1) t=S N t+t^(N+1) := sum_range_succ ..
    rw [expand,expand] at o; rw [expand] at cut; linarith only [o,cut,eq,nz]

end MathlibExt.Probability
