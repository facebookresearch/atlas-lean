/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set Finset Filter
open scoped Topology

/-- **The slope of a logarithmic power mean is the entropy cost of tilting the weights.**
Take positive scores on a nonempty finite probability space with every weight positive.
At order $p>0$ put $Z=\sum_i w_i x_i^p$, $M_p=Z^{1/p}$, and $v_i=w_i x_i^p/Z$.
The derivative of $\log M_p$ is $\sum_i v_i\log(v_i/w_i)/p^2$. It is positive for
nonconstant scores and zero for a constant score. As $p$ grows, $M_p$ tends to the
largest score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.13, p. 37, which asks for monotonicity of power norms of cube
scores at positive orders and the maximum endpoint. For positive scores and strictly positive
finite probability weights the logarithmic derivative as relative entropy, the strictness
criterion, and convergence to the maximum are proved here. -/
theorem power_mean_tilt_derivative {I : Type*} [Fintype I] [Nonempty I] (w x : I → ℝ)
    (hw : ∀ i, 0 < w i) (h₁ : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    let Z := fun p : ℝ => ∑ i,w i*(x i)^p
    let M := fun p : ℝ => (Z p)^(1/p)
    let v := fun (p : ℝ) i => w i*(x i)^p/Z p
    let K := fun p => ∑ i,v p i*log (v p i/w i)
    (∀ p : ℝ, 0<p → HasDerivAt (fun t => log (M t)) (K p/p^2) p ∧ 0≤K p ∧
      (K p=0 ↔ ∀ i j,x i=x j)) ∧
      (∀ j : I, (∀ i,x i≤x j) → Tendsto M atTop (𝓝 (x j))) := by
  classical
  intro Z M v K
  have zp p : 0<Z p := sum_pos (fun i _ => mul_pos (hw _) (rpow_pos_of_pos (hx i) p)) univ_nonempty
  have vp p i : 0<v p i := div_pos (mul_pos (hw _) (rpow_pos_of_pos (hx _) _)) (zp _)
  have vm p : ∑ i,v p i=1 := by dsimp [v]; rw [← sum_div,div_self (zp _).ne']
  constructor
  · intro p pp
    let A := ∑ i,w i*((x i)^p*log (x i))
    have dz : HasDerivAt Z A p := by
      dsimp only [Z,A]; apply HasDerivAt.fun_sum; intro i _
      simpa [mul_comm] using ((hasDerivAt_id p).const_rpow (hx i)).const_mul (w i)
    have slope := ((dz.log (zp p).ne').div (hasDerivAt_id p) pp.ne')
    have lk i : log (v p i/w i)=p*log (x i)-log (Z p) := by
      have eq : v p i/w i=(x i)^p/Z p := by dsimp [v]; field_simp [(hw i).ne',(zp p).ne']
      rw [eq,log_div (rpow_pos_of_pos (hx _) _).ne' (zp _).ne',log_rpow (hx _)]
    have kv : K p=p*A/Z p-log (Z p) := by
      dsimp [K]; simp_rw [lk,mul_sub,sum_sub_distrib,← sum_mul,vm,one_mul]; congr 1
      dsimp [v,A]; rw [mul_sum,sum_div]; apply sum_congr rfl; intro i _; ring
    have gap i : 0≤v p i*log (v p i/w i)-(v p i-w i) := by
      have z := one_sub_inv_le_log_of_pos (div_pos (vp p i) (hw i)); rw [inv_div] at z
      have e := mul_le_mul_of_nonneg_left z (vp p i).le
      rw [mul_sub,mul_one,mul_div_cancel₀ _ (vp p i).ne'] at e; linarith
    have eqGap i : v p i*log (v p i/w i)-(v p i-w i)=0 ↔ v p i=w i := by
      constructor
      · intro h; by_contra ne
        have vr : w i/v p i≠1 := by
          intro e; exact ne (by simpa using ((div_eq_iff (vp p i).ne').mp e).symm)
        have lt := log_lt_sub_one_of_pos (div_pos (hw i) (vp p i)) vr
        rw [log_div (hw i).ne' (vp p i).ne'] at lt
        rw [log_div (vp p i).ne' (hw i).ne'] at h
        have l := (lt_div_iff₀ (vp p i)).mp (show log (w i)-log (v p i)+1<w i/v p i by linarith)
        nlinarith only [h,l]
      · rintro e; rw [e,div_self (hw i).ne',log_one]; ring
    have total : (∑ i,(v p i*log (v p i/w i)-(v p i-w i)))=K p := by
      rw [sum_sub_distrib,sum_sub_distrib,vm,h₁]; dsimp [K]; ring
    refine ⟨?_,total ▸ sum_nonneg (fun i _ => gap i),?_⟩
    · have eq : (fun t => log (M t))=(fun t => log (Z t)/t) := by
        funext t; dsimp [M]; rw [log_rpow (zp _)]; ring
      rw [eq,kv]; apply slope.congr_deriv
      change (A/Z p*p-log (Z p)*1)/p^2=(p*A/Z p-log (Z p))/p^2; ring
    · rw [← total,sum_eq_zero_iff_of_nonneg (fun i _ => gap i)]
      constructor
      · intro h i j; have vi := (eqGap i).mp (h i (mem_univ _))
        have vj := (eqGap j).mp (h j (mem_univ _))
        dsimp only [v] at vi vj
        rw [div_eq_iff (zp p).ne'] at vi vj
        have hxi := mul_left_cancel₀ (hw i).ne' vi; have hxj := mul_left_cancel₀ (hw j).ne' vj
        exact (rpow_left_inj (hx i).le (hx j).le pp.ne').mp (hxi.trans hxj.symm)
      · intro h i _; apply (eqGap i).mpr
        have eq : Z p=(x i)^p := by dsimp [Z]; simp_rw [h _ i,← sum_mul,h₁,one_mul]
        dsimp only [v]; rw [eq,mul_div_cancel_right₀ _ (rpow_pos_of_pos (hx _) _).ne']
  · intro j top
    have wt : Tendsto (fun p : ℝ => (w j)^(1/p)) atTop (𝓝 1) := by
      simpa [one_div,Function.comp_def] using
        (continuousAt_const_rpow (hw j).ne' (b := 0)).tendsto.comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using wt.mul_const (x j)) tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with p pp
      have le := single_le_sum (f := fun i => w i*(x i)^p)
        (fun i _ => (mul_pos (hw _) (rpow_pos_of_pos (hx _) _)).le) (mem_univ j)
      have e := rpow_le_rpow (mul_pos (hw j) (rpow_pos_of_pos (hx _) _)).le le
        (one_div_pos.mpr pp).le
      simpa [M,Z,mul_rpow (hw j).le (rpow_pos_of_pos (hx j) _).le,
        ← rpow_mul (hx j).le,pp.ne'] using e
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with p pp
      have le : Z p≤(x j)^p := by
        apply le_trans (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (rpow_le_rpow (hx i).le (top i) pp.le) (hw i).le)
        rw [← sum_mul,h₁,one_mul]
      simpa [M,← rpow_mul (hx j).le,pp.ne'] using rpow_le_rpow (zp _).le le (one_div_pos.mpr pp).le

end MathlibExt.Complexity
