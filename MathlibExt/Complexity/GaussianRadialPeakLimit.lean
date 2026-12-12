/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Stirling Filter
open scoped Topology

private lemma positiveS {k : ℕ} (hk : 0 < k) : 0 < stirlingSeq k := by
  dsimp [stirlingSeq]; positivity

/-- **The maximal Gaussian radial density tends to the reciprocal square root of pi.**
In dimension $n+1$, substituting the maximizing radius $\sqrt n$ into the radial density
leaves $\sqrt2\,(n/2)^{n/2}e^{-n/2}/\Gamma((n+1)/2)$. Along all natural dimensions this
quantity tends to $1/\sqrt\pi$. The displayed expression fixes the normalization; the
claim concerns peak height, not the dependence on radius or dimension monotonicity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.17(c), p. 373, referring to formula (11.46) on p. 372, which
asks for monotonicity and the limit of the maximal Gaussian ball surface area. The large-
dimension limit of the explicit peak formula is proved here; the geometric surface-area
characterization and monotonicity between all successive dimensions are not claimed. -/
theorem gaussian_radial_peak_limit :
    Tendsto (fun n : ℕ => sqrt 2*((n:ℝ)/2)^((n:ℝ)/2)*exp (-(n:ℝ)/2)/Gamma (((n:ℝ)+1)/2))
      atTop (𝓝 (1/sqrt π)) := by
  let P (n : ℕ) := sqrt 2*((n:ℝ)/2)^((n:ℝ)/2)*exp (-(n:ℝ)/2)/Gamma (((n:ℝ)+1)/2)
  change Tendsto P _ _
  have sqpi := sqrt_pos.mpr pi_pos
  have posk : ∀ᶠ k : ℕ in atTop, 0<k := eventually_gt_atTop 0
  have even {k : ℕ} (hk : 0<k) : P (2*k)=stirlingSeq k/(stirlingSeq (2*k)*sqrt π) := by
    have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
    have dup := Gamma_mul_Gamma_add_half_of_pos (s := (k:ℝ)+1/2) (by positivity)
    rw [show (k:ℝ)+1/2+1/2=k+1 by ring,Gamma_nat_eq_factorial,
      show 2*((k:ℝ)+1/2)=(2*k:ℕ)+1 by push_cast; ring,Gamma_nat_eq_factorial] at dup
    have ep : (1-((2*k:ℕ)+1):ℝ) = -((2*k:ℕ):ℝ) := by push_cast; ring
    rw [ep,rpow_neg (by norm_num),rpow_natCast] at dup
    dsimp only [P]; push_cast
    rw [show 2*(k:ℝ)/2=k by ring,rpow_natCast,show -(2*(k:ℝ))/2= -(k:ℝ) by ring,
      show (2*(k:ℝ)+1)/2=k+1/2 by ring]
    have nz := Gamma_pos_of_pos (by positivity : 0<(k:ℝ)+1/2)
    have den := (positiveS (show 0<2*k by omega))
    apply (div_eq_div_iff nz.ne' (mul_pos den sqpi).ne').mpr
    dsimp only [stirlingSeq]; push_cast
    rw [show 2*(2*(k:ℝ))=2^2*k by ring,sqrt_mul (by norm_num : (0:ℝ)≤2^2),sqrt_sq (by norm_num),
      show (2*(k:ℝ)/exp 1)=(2:ℝ)*(k/exp 1) by ring,mul_pow,exp_neg,
      show exp (k:ℝ)=exp 1^k by simp,sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have sk := sqrt_pos.mpr kp; have st := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
    rw [div_pow,pow_mul,pow_mul] ; field_simp at dup ⊢
    ring_nf at dup ⊢
    rw [sq_sqrt (by norm_num : (0:ℝ)≤2),pow_mul (exp 1),inv_pow]
    have e4 : (2:ℝ)^(k*2)=4^k := by rw [Nat.mul_comm,pow_mul]; norm_num
    rw [e4] at dup; field_simp
    rw [show (1+2*(k:ℝ))/2=1/2+k by ring]; linear_combination dup.symm
  let b (m : ℕ) := 1+(-1/2:ℝ)/m
  have odd {m : ℕ} (hm : 0<m) : P (2*m-1)= b m^m*exp (1/2)/(sqrt (b m)*stirlingSeq m) := by
    have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
    have one : 1≤(m:ℝ) := by exact_mod_cast hm
    have bp : 0<b m := by dsimp [b]; field_simp; linarith
    have mval : (m:ℝ)-1/2=m*b m := by dsimp [b]; field_simp; ring
    have g := Gamma_add_one mp.ne'; rw [Gamma_nat_eq_factorial] at g
    dsimp only [P]; rw [Nat.cast_sub (show 1≤2*m by omega)]; push_cast
    rw [show (2*(m:ℝ)-1)/2=m-1/2 by ring,show (2*(m:ℝ)-1+1)/2=m by ring,
      show -(2*(m:ℝ)-1)/2=1/2-m by ring,exp_sub,rpow_sub (by linarith : (0:ℝ)<m-1/2),
      rpow_natCast,← sqrt_eq_rpow,mval,mul_pow,sqrt_mul mp.le]
    rw [show exp (m:ℝ)=exp 1^m by simp]
    dsimp only [stirlingSeq]; rw [sqrt_mul (by norm_num : (0:ℝ)≤2), div_pow]
    have sm := sqrt_pos.mpr mp; have sb := sqrt_pos.mpr bp; have gm := Gamma_pos_of_pos mp
    field_simp [sm.ne',sb.ne',gm.ne']; rw [sq_sqrt mp.le]; exact g
  have sk := tendsto_stirlingSeq_sqrt_pi
  have sk2 := sk.comp (tendsto_id.const_mul_atTop' (show 0<(2:ℕ) by decide))
  have el : Tendsto (fun k => P (2*k)) atTop (𝓝 (1/sqrt π)) := by
    have h := sk.div (sk2.mul_const (sqrt π)) (mul_pos sqpi sqpi).ne'
    convert h.congr' (posk.mono fun k hk => (even hk).symm) using 1; field_simp
  have bl : Tendsto b atTop (𝓝 1) := by
    have h := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (-1/2:ℝ))
    simpa [b] using h.const_add 1
  have blp : Tendsto (fun m => b m^m) atTop (𝓝 (exp (-1/2))) := tendsto_one_add_div_pow_exp _
  have ol : Tendsto (fun m => P (2*m-1)) atTop (𝓝 (1/sqrt π)) := by
    have h := (blp.mul_const (exp (1/2))).div (bl.sqrt.mul sk) (by simpa using sqpi.ne')
    convert h.congr' (posk.mono fun m hm => (odd hm).symm) using 1
    rw [← exp_add]; norm_num
  apply Metric.tendsto_atTop.mpr; intro ε epos
  obtain ⟨a,ha⟩ := Metric.tendsto_atTop.mp el ε epos
  obtain ⟨c,hc⟩ := Metric.tendsto_atTop.mp ol ε epos
  refine ⟨2*(a+c)+2,?_⟩; intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simpa only [show 2*(n/2)=n by omega] using ha (n/2) (by omega)
  · simpa only [show 2*(n/2+1)-1=n by omega] using hc (n/2+1) (by omega)

end MathlibExt.Complexity
