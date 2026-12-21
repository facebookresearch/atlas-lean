/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **The logarithmic mean determines the Chernoff tilt between Poisson laws.**
For rates $0<a<b$, put $L=(b-a)/\log(b/a)$. The power affinity of the two count laws at
tilt $t$ equals the exponential of $a(b/a)^t-(1-t)a-tb$. Its negative log has a unique
maximum at $t=\log(L/a)/\log(b/a)$, strictly between zero and one. The maximum equals
the Poisson divergence from rate $L$ to either endpoint. Logarithms are natural.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §16.1, (16.2), p. 315 (definition of Chernoff information); Theorem 15.3(f),
p. 293, and the proof of Theorem 15.6(a), p. 296 (uniqueness of the optimal tilt);
Corollary 16.2, p. 315, and Theorem 16.3(a), p. 317 (at the optimal tilt the two divergences
agree). Proved here: the Poisson closed forms.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_logmean_chernoff (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let s := log (b/a)
    let L := (b-a)/s
    let u := log (L/a)/s
    let rate := fun t : ℝ => a*exp (t*s)
    let J := fun t : ℝ => (1-t)*a+t*b-rate t
    let D := fun m => L*log (L/m)-L+m
    let mass := fun (m : ℝ) (n : ℕ) => exp (-m)*m^n/n.factorial
    (∀ t : ℝ, (∑' n : ℕ, exp ((1-t)*log (mass a n)+t*log (mass b n))) = exp (-J t)) ∧
      u ∈ Set.Ioo 0 1 ∧ J u = D a ∧ D a = D b ∧
      ∀ t : ℝ, J t ≤ J u ∧ (J t=J u ↔ t=u) := by
  intro s L u rate J D mass
  have hb := ha.trans hab
  have rpos := div_pos hb ha
  have rbig := (one_lt_div ha).mpr hab
  have sp : 0 < s := log_pos rbig
  have scale : L*s = b-a := by dsimp only [L]; field_simp
  have lpos : 0 < L := div_pos (sub_pos.mpr hab) sp
  have lower : a < L := by
    apply (lt_div_iff₀ sp).mpr
    have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos rpos rbig.ne') ha
    change a*log (b/a) < _; convert h using 1; field_simp
  have upper : L < b := by
    apply (div_lt_iff₀ sp).mpr
    have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos ha hb)
      (ne_of_lt ((div_lt_one hb).mpr hab))) hb
    dsimp only [s]; rw [log_div ha.ne' hb.ne'] at h; rw [log_div hb.ne' ha.ne']
    field_simp at h; nlinarith only [h]
  have us : u*s = log (L/a) := by dsimp only [u]; field_simp
  have center : rate u=L := by dsimp only [rate]; rw [us,exp_log (div_pos lpos ha)]; field_simp
  have ds : log (L/a)-log (L/b)=s := by
    dsimp only [s]; rw [log_div lpos.ne' ha.ne',log_div lpos.ne' hb.ne',log_div hb.ne' ha.ne']; ring
  have gap t : J u-J t = L*(exp ((t-u)*s)-1-(t-u)*s) := by
    have shift : rate t = L*exp ((t-u)*s) := by
      rw [←center]; dsimp only [rate]; rw [mul_assoc,←exp_add]; congr 2; ring
    dsimp only [J]; rw [center,shift]; linear_combination (t-u)*scale
  refine ⟨?_,⟨div_pos (log_pos ((one_lt_div ha).mpr lower)) sp,(div_lt_one sp).mpr
    (log_lt_log (div_pos lpos ha) ((div_lt_div_iff_of_pos_right ha).mpr upper))⟩,?_,?_,?_⟩
  · intro t
    have lm (m : ℝ) (hm : 0 < m) (n : ℕ) :
        log (mass m n) = -m+(n:ℝ)*log m-log n.factorial := by
      dsimp only [mass]; rw [log_div (by positivity) (by positivity),
        log_mul (exp_pos _).ne' (pow_ne_zero _ hm.ne'),log_exp,log_pow]
    have rt : 0 < rate t := mul_pos ha (exp_pos _)
    have lr : log (rate t) = log a + t*s := by
      dsimp only [rate]; rw [log_mul ha.ne' (exp_pos _).ne',log_exp]
    have term (n : ℕ) : exp ((1-t)*log (mass a n)+t*log (mass b n)) =
        exp (-((1-t)*a+t*b)) * (rate t)^n/n.factorial := by
      apply log_injOn_pos (exp_pos _)
        (by positivity : 0 < exp (-((1-t)*a+t*b))*(rate t)^n/n.factorial)
      rw [log_exp,lm a ha,lm b hb,log_div (by positivity) (by positivity),
        log_mul (exp_pos _).ne' (pow_ne_zero _ rt.ne'), log_exp,log_pow,lr]
      dsimp only [s]; rw [log_div hb.ne' ha.ne']; ring
    simp_rw [term,mul_div_assoc]
    rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp (rate t)).tsum_eq,
      ←Real.exp_eq_exp_ℝ,←exp_add]; dsimp only [J]; congr 1; ring
  · dsimp only [J,D]; rw [center,←us]; linear_combination -u*scale
  · dsimp only [D]; linear_combination L*ds+scale
  · intro t
    have lo := mul_nonneg lpos.le (show 0 ≤ exp ((t-u)*s)-1-(t-u)*s by
      linarith only [add_one_le_exp ((t-u)*s)])
    refine ⟨by linarith only [gap t,lo], ⟨?_,fun eq => eq ▸ rfl⟩⟩
    intro eq; by_contra ne
    have pos := add_one_lt_exp (mul_ne_zero (sub_ne_zero.mpr ne) sp.ne')
    have z := mul_pos lpos (show 0 < exp ((t-u)*s)-1-(t-u)*s by linarith only [pos])
    linarith only [eq,gap t,z]

end InformationTheory
