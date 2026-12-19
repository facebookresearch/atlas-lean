/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A distinct-name report lottery with a mixed background

One delegation has a single name, the other two equally likely names. Each of $n+2$
independent background tickets goes to the first delegation with probability $t$. The
reported name is drawn uniformly from all *distinct* names present after one final ticket is
added. Comparing a final ticket sent to the first delegation with one sent to the second, the
increase in the first delegation's report probability is $F_n(t)/6$, where $F_n$ is the
polynomial of `distinct_badge_hidden_gain`: by inclusion and exclusion over the set of names
present among the background tickets, its terms count the cases where one or both delegations
still lack a name. Equal per-name traffic is $t=1/3$. This reading is not formalised here; the
theorem is stated for the polynomial.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set Real Filter Topology

private noncomputable def loss (m : ℕ) (t : ℝ) :=
  2*t^(m+1)+(2+(1/2:ℝ)^(m+1))*(1-t)^(m+1)+((1+t)/2)^(m+1)

private theorem design (m : ℕ) (pm : 0 < m) : ∃ u ∈ Ioo (1:ℝ) 2,
    u^m+4*(u-1/2)^m=4+(1/2:ℝ)^m ∧
    let t := (2*u-1)/(2*u+1)
    ∀ v∈Icc (0:ℝ) 1,v≠t → loss m t<loss m v := by
  let g := fun u : ℝ => u^m+4*(u-1/2)^m
  let w := 4+(1/2:ℝ)^m
  have small : (1/2:ℝ)^m≤1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) pm
  have lo : g 1<w := by dsimp [g,w]; norm_num; linarith only [small]
  have hi : w<g 2 := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=m)
    have big : (3/2:ℝ)≤(3/2:ℝ)^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) pm
    dsimp [g,w]; norm_num; nlinarith only [h,big,small]
  obtain ⟨u,hu,hit⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)≤2)
    (show ContinuousOn g (Icc 1 2) by dsimp [g]; fun_prop)
    (show w∈Icc (g 1) (g 2) from ⟨lo.le,hi.le⟩)
  have pu : 1<u := lt_of_le_of_ne hu.1 (fun e => lo.ne (e ▸ hit))
  have top : u<2 := lt_of_le_of_ne hu.2 (fun e => hi.ne (e ▸ hit.symm))
  refine ⟨u,⟨pu,top⟩,hit,?_⟩; intro t; have den : 0<2*u+1 := by linarith
  have id : t*(2*u+1)=2*u-1 := div_mul_cancel₀ _ den.ne'
  have p : 0<t := div_pos (by linarith) den
  have q : t<1 := (div_lt_one den).mpr (by linarith)
  let D := fun y : ℝ => 2*y^m-(2+(1/2:ℝ)^(m+1))*(1-y)^m+(1/2)*((1+y)/2)^m
  have derivat y : HasDerivAt (loss m) (((m:ℝ)+1)*D y) y := by
    have ha := ((hasDerivAt_id y).pow (m+1)).const_mul (2:ℝ)
    have hb := (((hasDerivAt_id y).const_sub 1).pow (m+1)).const_mul (2+(1/2:ℝ)^(m+1))
    have hc := (((hasDerivAt_id y).const_add 1).div_const 2).pow (m+1)
    have h := (ha.add hb).add hc
    convert h using 1
    · rfl
    · simp [D]; ring
  have root : D t=0 := by
    have a : t=(u-1/2)*(1-t) := by linarith only [id]
    have b : (1+t)/2=u*(1-t) := by linarith only [id]
    dsimp only [D]; rw [b,show t^m=((u-1/2)*(1-t))^m by rw [←a],mul_pow,mul_pow,pow_succ]
    change u^m+4*(u-1/2)^m=4+(1/2:ℝ)^m at hit
    linear_combination ((1-t)^m/2)*hit
  have inc : StrictMonoOn D (Icc 0 1) := by
    intro a ha b hb h; dsimp only [D]
    have l := pow_lt_pow_left₀ h ha.1 pm.ne'
    have r := pow_le_pow_left₀ (sub_nonneg.mpr hb.2) (sub_le_sub_left h.le 1) m
    have plus : ((1+a)/2)^m≤((1+b)/2)^m := by gcongr; linarith [ha.1]
    nlinarith only [l,r,plus,
      mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤1/2) (m+1)) (sub_nonneg.mpr r)]
  have cont := fun y => (derivat y).continuousAt
  have left : StrictAntiOn (loss m) (Icc 0 t) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (continuous_iff_continuousAt.mpr cont).continuousOn (fun y hy => by
      rw [interior_Icc] at hy; rw [(derivat y).deriv,←mul_zero ((m:ℝ)+1),←root]
      exact mul_lt_mul_of_pos_left (inc ⟨hy.1.le,hy.2.le.trans q.le⟩ ⟨p.le,q.le⟩ hy.2)
        (by positivity))
  have right : StrictMonoOn (loss m) (Icc t 1) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (continuous_iff_continuousAt.mpr cont).continuousOn (fun y hy => by
      rw [interior_Icc] at hy; rw [(derivat y).deriv,←mul_zero ((m:ℝ)+1),←root]
      exact mul_lt_mul_of_pos_left (inc ⟨p.le,q.le⟩ ⟨p.le.trans hy.1.le,hy.2.le⟩ hy.1)
        (by positivity))
  intro v hv ne; rcases lt_or_gt_of_ne ne with l|h
  · exact left ⟨hv.1,l.le⟩ ⟨p.le,le_rfl⟩ l
  · exact right ⟨le_rfl,q.le⟩ ⟨h.le,hv.2⟩ h

/-- **The least responsive distinct-name audit is displaced from equal ticket weights.**
For $n\in\mathbb N$ and real $t$ let
$F_n(t)=2t^{n+2}+(2+2^{-(n+2)})(1-t)^{n+2}+((1+t)/2)^{n+2}$. There is a sequence
$(x_n)$ with $1/3<x_n<1$ for every $n$ such that $x_n$ is the unique minimiser of $F_n$ on
$[0,1]$: $F_n(x_n)<F_n(t)$ for every $t\in[0,1]$ with $t\ne x_n$. Moreover
$(n+1)(x_n-1/3)\to 4\log(4)/9$ and $F_n(x_n)/F_n(1/3)\to 2/\exp(2\log(4)/3)$, about
$0.794$, as $n\to\infty$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines the product distribution of independent
draws. The last-ticket comparison, the optimal mixture displacement and the limiting response
ratio are proved here. -/
theorem distinct_badge_hidden_gain :
    let F := fun n (t : ℝ) => 2*t^(n+2)+(2+(1/2:ℝ)^(n+2))*(1-t)^(n+2)+((1+t)/2)^(n+2)
    ∃ x : ℕ → ℝ,(∀ n,x n∈Ioo (1/3:ℝ) 1 ∧
      ∀ t∈Icc (0:ℝ) 1,t≠x n → F n (x n)<F n t) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)*(x n-1/3)) atTop (𝓝 (4*log 4/9)) ∧
      Tendsto (fun n => F n (x n)/F n (1/3)) atTop (𝓝 (2/exp (2*log 4/3))) := by
  intro F
  choose u box eq using fun n : ℕ => design (n+1) (Nat.zero_lt_succ n)
  let x := fun n => (2*u n-1)/(2*u n+1)
  have den n : 0<2*u n+1 := by linarith [(box n).1]
  have id n : x n*(2*u n+1)=2*u n-1 := div_mul_cancel₀ _ (den n).ne'
  refine ⟨x,fun n => ⟨⟨(lt_div_iff₀ (den n)).mpr (by linarith [(box n).1]),
    (div_lt_one (den n)).mpr (by linarith)⟩,(eq n).2⟩,?_⟩
  let m := fun n : ℕ => (n:ℝ)+1
  have eqn n := (eq n).1
  have cap n : (u n)^(n+1)≤5 := by
    have h : 0≤(u n-1/2)^(n+1) := pow_nonneg (by linarith [(box n).1]) _
    linarith only [eqn n,h,pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (n:=n+1) (by norm_num)]
  have invm : Tendsto (fun n => 1/m n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have small : Tendsto (fun n => u n-1) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (box n).1.le) (g:=fun n => 4*(1/m n))
    · intro n; rw [mul_one_div,le_div_iff₀ (show 0<m n by dsimp [m]; positivity)]
      have h := one_add_mul_le_pow (show -2≤u n-1 by linarith [(box n).1]) (n+1)
      simp only [add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
      dsimp only [m]; linarith only [h,cap n]
    · simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul invm
  have unit : Tendsto u atTop (𝓝 1) := by simpa using small.add (tendsto_const_nhds (x:=(1:ℝ)))
  have vanish : Tendsto (fun n => (u n-1/2)^(n+1)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => pow_nonneg (by linarith [(box n).1]) _)
      (g:=fun n : ℕ => (3/4:ℝ)^(n+1))
    · filter_upwards [unit.eventually_lt_const (by norm_num : (1:ℝ)<5/4)] with n h
      apply pow_le_pow_left₀ (by linarith [(box n).1]); linarith
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
  have half : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have power : Tendsto (fun n => (u n)^(n+1)) atTop (𝓝 4) := by
    have lim := ((tendsto_const_nhds (x:=(4:ℝ))).add half).sub
      ((tendsto_const_nhds (x:=(4:ℝ))).mul vanish)
    convert lim.congr (fun n =>
      show 4+(1/2:ℝ)^(n+1)-4*(u n-1/2)^(n+1)=(u n)^(n+1) by
        linarith only [eqn n]) using 1; norm_num
  have logu : Tendsto (fun n => m n*log (u n)) atTop (𝓝 (log 4)) := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one,m] using power.log (by norm_num)
  have cmp n : u n-1≤u n*log (u n) := by
    have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (zero_lt_one.trans (box n).1))
      (zero_le_one.trans (box n).1.le)
    rwa [mul_sub,mul_one,mul_inv_cancel₀ (zero_lt_one.trans (box n).1).ne'] at a
  have dev : Tendsto (fun n => m n*(u n-1)) atTop (𝓝 (log 4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le logu
      (show Tendsto (fun n => u n*(m n*log (u n))) _ _ by simpa using unit.mul logu)
    · intro n; exact mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans (box n).1))
        (by dsimp [m]; positivity)
    · intro n; change m n*(u n-1)≤u n*(m n*log (u n)); rw [mul_left_comm (u n)]
      exact mul_le_mul_of_nonneg_left (cmp n) (by dsimp [m]; positivity)
  let v := fun n => (2*u n+1)/3
  have vlim : Tendsto v atTop (𝓝 1) := by
    convert (((tendsto_const_nhds (x:=(2:ℝ))).mul unit).add_const 1).div_const 3 using 1
    norm_num [v]
  have vpos n : 0<v n := div_pos (den n) (by norm_num)
  have vd : Tendsto (fun n => m n*(v n-1)) atTop (𝓝 (2*log 4/3)) := by
    convert ((tendsto_const_nhds (x:=(2/3:ℝ))).mul dev) using 1 <;> ring
    funext n; dsimp [v]; ring
  have vl : Tendsto (fun n => m n*log (v n)) atTop (𝓝 (2*log 4/3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun n => m n*(v n-1)/v n) _ _ by
      have hh := vd.div vlim (by norm_num : (1:ℝ)≠0)
      change Tendsto (fun n => m n*(v n-1)/v n) atTop (𝓝 ((2*log 4/3)/1)) at hh
      simpa only [div_one] using hh) vd
    · intro n; apply (div_le_iff₀ (vpos n)).mpr
      have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (vpos n)) (vpos n).le
      rw [mul_sub,mul_one,mul_inv_cancel₀ (vpos n).ne'] at a
      nlinarith only [mul_le_mul_of_nonneg_left a (show 0≤m n by dsimp [m]; positivity)]
    · intro n; exact mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (vpos n)) (by dsimp [m]; positivity)
  have factor : Tendsto (fun n => (v n)^(n+2)) atTop (𝓝 (exp (2*log 4/3))) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp vl).mul vlim
    have idp n : exp (m n*log (v n))=(v n)^(n+1) := by
      rw [show m n=((n+1:ℕ):ℝ) by simp [m],Real.exp_nat_mul,exp_log (vpos n)]
    change Tendsto (fun n => exp (m n*log (v n))*v n) atTop (𝓝 (exp (2*log 4/3)*1)) at h
    simpa only [idp,pow_succ _ (_+1),mul_one] using h
  constructor
  · have lim := ((tendsto_const_nhds (x:=(4/3:ℝ))).mul dev).div
      (((tendsto_const_nhds (x:=(2:ℝ))).mul unit).add_const 1) (by norm_num)
    have val : 4/3*log 4/(2*1+1)=4*log 4/9 := by ring
    rw [←val]; apply lim.congr; intro n; symm
    change m n*(x n-1/3)=(4/3*(m n*(u n-1)))/(2*u n+1)
    apply (eq_div_iff (den n).ne').mpr; nlinarith only [congrArg (fun t => m n*t) (id n)]
  · let W := fun n => 2*(u n-1/2)^(n+2)+(2+(1/2:ℝ)^(n+2))+(u n)^(n+2)
    have h1 := vanish.mul (unit.sub_const (1/2)); have h2 := power.mul unit
    have h3 := half.mul (tendsto_const_nhds (x:=(1/2:ℝ)))
    have wl : Tendsto W atTop (𝓝 6) := by
      convert (((tendsto_const_nhds (x:=(2:ℝ))).mul h1).add
        ((tendsto_const_nhds (x:=(2:ℝ))).add h3)).add h2 using 1 <;>
          norm_num [W,pow_succ]
    have bl : Tendsto (fun n : ℕ => 3+3*(1/2:ℝ)^(n+2)) atTop (𝓝 3) := by
      convert (tendsto_const_nhds (x:=(3:ℝ))).add
        ((tendsto_const_nhds (x:=(3:ℝ))).mul h3) using 1 <;> norm_num [pow_succ]
    have lim := wl.div (factor.mul bl) (mul_ne_zero (exp_pos _).ne' (by norm_num))
    have val : 6/(exp (2*log 4/3)*3)=2/exp (2*log 4/3) := by ring
    rw [←val]; apply lim.congr; intro n; symm
    change F n (x n)/F n (1/3)=W n/((v n)^(n+2)*(3+3*(1/2:ℝ)^(n+2)))
    have b : (1-x n)*v n=2/3 := by dsimp only [v]; linarith only [id n]
    have a : x n=(u n-1/2)*(1-x n) := by linarith only [id n]
    have c : (1+x n)/2=u n*(1-x n) := by linarith only [id n]
    have ref : F n (1/3)=(2/3:ℝ)^(n+2)*(3+3*(1/2:ℝ)^(n+2)) := by
      dsimp only [F]; rw [show (1:ℝ)/3=(2/3)*(1/2) by ring,show 1-2/3*(1/2:ℝ)=2/3 by ring,
        show (1+2/3*(1/2:ℝ))/2=2/3 by ring,mul_pow]; ring
    have top : F n (x n)=(1-x n)^(n+2)*W n := by
      dsimp only [F,W]; rw [c,
        show (x n)^(n+2)=((u n-1/2)*(1-x n))^(n+2) by rw [←a],mul_pow,mul_pow]; ring
    rw [ref,top,div_eq_div_iff (by positivity) (mul_ne_zero (pow_pos (vpos n) _).ne'
      (by positivity))]
    rw [show (2/3:ℝ)^(n+2)= (1-x n)^(n+2)*(v n)^(n+2) by rw [←mul_pow,b]]; ring

end MathlibExt.Probability
