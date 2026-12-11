/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Set Finset

private lemma profile (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let F := fun u : ℝ => klFun (1+u)+klFun (1-u)
    t^2 ≤ F t ∧ F t ≤ 2*log 2*t^2 := by
  intro F
  let d := fun u : ℝ => log (1+u)-log (1-u)
  have der (u : ℝ) (h : |u| < 1) : HasDerivAt F (d u) u := by
    have hh := abs_lt.mp h
    have a := (hasDerivAt_klFun (by linarith [hh.1] : 1+u ≠ 0)).comp u
      ((hasDerivAt_id u).const_add 1)
    have b := (hasDerivAt_klFun (by linarith [hh.2] : 1-u ≠ 0)).comp u
      ((hasDerivAt_id u).const_sub 1)
    have e := a.add b; change HasDerivAt F _ u at e; simpa [d,sub_eq_add_neg] using e
  have series (u : ℝ) (hu : u ∈ Set.Ioo 0 1) := hasSum_log_sub_log_of_abs_lt_one
    (by rw [abs_of_pos hu.1]; exact hu.2 : |u| < 1)
  have lower (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : 2*u ≤ d u := by
    have u0 := hu.1
    have h := (series u hu).summable.sum_le_tsum ({0} : Finset ℕ) (fun i _ => by positivity)
    rw [(series u hu).tsum_eq] at h; simpa [d] using h
  have contraction (u : ℝ) (hu : u ∈ Set.Ioo 0 1) : d (t*u) ≤ t*d u := by
    have h' : |t*u| < 1 := by rw [abs_of_nonneg (mul_nonneg ht.1 hu.1.le)];
                              exact (mul_le_of_le_one_left hu.1.le ht.2).trans_lt hu.2
    apply hasSum_le _ (hasSum_log_sub_log_of_abs_lt_one h') ((series u hu).mul_left t)
    intro i; rw [mul_pow]; have hp : t^(2*i+1) ≤ t := by
      rw [pow_succ]; exact mul_le_of_le_one_left ht.1 (pow_le_one₀ ht.1 ht.2)
    have u0 := hu.1
    have h0 : 0 ≤ 2*(1/(2*(i:ℝ)+1))*u^(2*i+1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp h0]
  have mono1 : MonotoneOn (fun u : ℝ => F u - u^2) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun u => d u-2*u)
    · dsimp [F]; fun_prop
    · intro u hu; rw [interior_Icc] at hu
      have h := (der u (by rw [abs_of_pos hu.1]; exact hu.2)).sub (hasDerivAt_pow 2 u)
      change HasDerivAt (fun u => F u-u^2) _ u at h
      simpa using h.hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu; exact sub_nonneg.mpr (lower u hu)
  have mono2 : MonotoneOn (fun u : ℝ => t^2*F u-F (t*u)) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun u => t^2*d u-t*d (t*u))
    · dsimp [F]; fun_prop
    · intro u hu; rw [interior_Icc] at hu
      have h : |t*u| < 1 := by rw [abs_of_nonneg (mul_nonneg ht.1 hu.1.le)];
                                exact (mul_le_of_le_one_left hu.1.le ht.2).trans_lt hu.2
      have hh := ((der u (by rw [abs_of_pos hu.1]; exact hu.2)).const_mul (t^2)).sub
        ((der (t*u) h).comp u ((hasDerivAt_id u).const_mul t))
      change HasDerivAt (fun u => t^2*F u-F (t*u)) _ u at hh
      simpa [mul_comm] using hh.hasDerivWithinAt
    · intro u hu; rw [interior_Icc] at hu
      nlinarith [mul_le_mul_of_nonneg_left (contraction u hu) ht.1]
  have h1 := mono1 (left_mem_Icc.mpr zero_le_one) ht ht.1
  have h2 := mono2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have e0 : F 0 = 0 := by simp [F,klFun_one]
  have e1 : F 1 = 2*log 2 := by norm_num [F,klFun]; ring
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one,e0,e1,sub_zero] at h1 h2
  constructor <;> linarith

/-- **Comparison of Le Cam and Jensen–Shannon divergences.** For probability mass functions
$p,q$ on a finite alphabet put $m=(p+q)/2$. In nats use the sum, not the average, of the two
KL divergences to $m$ as $J$. Define $L=\tfrac12\sum_x (p_x-q_x)^2/(p_x+q_x)$, counting
common zero atoms as zero. Then $L\le J\le(2\log 2)L$. The inequalities also hold for
unnormalized nonnegative masses with these same sum formulas.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.6, (7.36), p. 133; definitions (7.7)–(7.8), p. 117. The cited comparison
is for probability laws. The extension to unnormalized nonnegative masses is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem jensen_shannon_lecam_comparison {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    let m := fun x => (p x+q x)/2
    let J := ∑ x, (p x*log (p x/m x)+q x*log (q x/m x))
    let L := ∑ x, (p x-q x)^2/(2*(p x+q x))
    L ≤ J ∧ J ≤ (2*log 2)*L := by
  intro m J L
  have atom (x) : let a := (p x-q x)^2/(2*(p x+q x)); let b := p x*log (p x/m x)+q x*log (q x/m x)
                  a ≤ b ∧ b ≤ (2*log 2)*a := by
    by_cases h : p x+q x = 0
    · have p0 : p x = 0 := by linarith [hp x,hq x]
      have q0 : q x = 0 := by linarith [hp x,hq x]
      simp [p0,q0]
    let u := (p x-q x)/(p x+q x)
    have hsum := lt_of_le_of_ne (add_nonneg (hp x) (hq x)) (Ne.symm h)
    have hh := profile |u| ⟨abs_nonneg _, by rw [abs_div,abs_of_pos hsum,div_le_one hsum,abs_le];
                                             constructor <;> linarith [hp x,hq x]⟩
    let F := fun t : ℝ => klFun (1+t)+klFun (1-t)
    have even : F |u| = F u := by rcases abs_choice u with e | e <;> rw [e];
                                    simp [F,sub_eq_add_neg,add_comm]
    change |u|^2 ≤ F |u| ∧ F |u| ≤ 2*log 2*|u|^2 at hh
    rw [even,sq_abs] at hh
    have mp : m x * (1+u) = p x := by dsimp [u,m]; field_simp; ring
    have mq : m x * (1-u) = q x := by dsimp [u,m]; field_simp; ring
    have hm : 0 < m x := half_pos hsum
    have eq : m x*F u = p x*log (p x/m x)+q x*log (q x/m x) := by
      dsimp [F,klFun]; rw [show p x/m x = 1+u from (div_eq_iff hm.ne').mpr (by linarith),
        show q x/m x = 1-u from (div_eq_iff hm.ne').mpr (by linarith)]
      linear_combination (log (1+u))*mp + (log (1-u))*mq
    have el : m x*u^2 = (p x-q x)^2/(2*(p x+q x)) := by dsimp [m,u]; field_simp
    dsimp only; rw [← el,← eq]; constructor
    · exact mul_le_mul_of_nonneg_left hh.1 hm.le
    · nlinarith [mul_le_mul_of_nonneg_left hh.2 hm.le]
  refine ⟨sum_le_sum (fun x _ => (atom x).1),?_⟩
  dsimp only [J,L]; rw [mul_sum]; exact sum_le_sum fun x _ => (atom x).2

end InformationTheory
