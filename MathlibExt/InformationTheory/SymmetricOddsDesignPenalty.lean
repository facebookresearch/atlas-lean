/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Symmetric uncertainty about baseline odds makes a balanced two-arm design minimax.**
At baseline odds $x$ the second arm has odds $k^2x$, with $k>1$. Estimating a log odds
ratio with allocation fraction $t$ gives scaled variance $g(k^2x)/t+g(x)/(1-t)$, where
$g(x)=2+x+1/x$. If $x$ ranges from $1/(kr)$ to $r/k$ with $r>1$, the two extreme designs
in the nuisance parameter swap arm costs. Their maximum is the worst variance over the
whole interval. Half allocation is its unique minimizer; its regret has both an absolute
and a quadratic term in the departure from balance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (Bernoulli parameter estimation).
Proved here: the minimax allocation and exact excess variance across the baseline odds range.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_odds_design_penalty (k r : ℝ) (hk : 1 < k) (hr : 1 < r) :
    let g := fun x : ℝ => 2+x+1/x; let l := 1/(k*r); let h := r/k
    let V := fun t x : ℝ => g (k^2*x)/t+g x/(1-t)
    let A := g (k*r); let B := g (r/k); let W := fun t => max (V t l) (V t h)
    A>B ∧ ∀ t∈Set.Ioo (0:ℝ) 1,(∀ x∈Set.Icc l h,V t x≤W t) ∧
      (W t-W (1/2))*(2*t*(1-t))=(A+B)*(1-2*t)^2+(A-B)*|1-2*t| ∧
      W (1/2)≤W t ∧ (W (1/2)=W t ↔ t=1/2) := by
  intro g l h V A B W
  have kp := zero_lt_one.trans hk; have rp := zero_lt_one.trans hr
  have lp : 0<l := by dsimp only [l]; positivity
  have hpos : 0<h := div_pos rp kp
  have lh : l<h := by
    dsimp only [l,h]; rw [div_lt_div_iff₀ (mul_pos kp rp) kp]
    nlinarith only [mul_pos kp (mul_pos (sub_pos.mpr hr) (by linarith : 0<r+1))]
  have diff : A-B=(k-1/k)*(r-1/r) := by dsimp only [A,B,g]; field_simp; ring
  have ge (x : ℝ) (p : 1<x) : 0<x-1/x := by
    have z := zero_lt_one.trans p; rw [sub_pos,div_lt_iff₀ z]
    nlinarith only [mul_pos (sub_pos.mpr p) (by linarith : 0<x+1)]
  have ab : B<A := sub_pos.mp (diff ▸ mul_pos (ge _ hk) (ge _ hr))
  have pb : 0<B := by dsimp only [B,g]; positivity
  have ends t : V t l=B/t+A/(1-t) ∧ V t h=A/t+B/(1-t) := by
    dsimp only [V,l,h,A,B,g]; constructor <;> congr 1 <;> congr 1 <;> field_simp <;> ring
  have half : W (1/2)=2*(A+B) := by dsimp only [W]; rw [(ends _).1,(ends _).2]; ring_nf; simp
  refine ⟨ab,?_⟩; intro t ht
  have tp : 0<t := ht.1; have top := sub_pos.mpr ht.2
  have den := mul_pos tp top
  have px x (hx : x∈Set.Icc l h) : V t x≤W t := by
    have xp := lp.trans_le hx.1
    let α := (h-x)/(h-l); let β := (x-l)/(h-l)
    have an : 0≤α := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr lh).le
    have bn : 0≤β := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr lh).le
    have sum : α+β=1 := by dsimp only [α,β]; field_simp; ring
    have chord : α*V t l+β*V t h-V t x=(1/(k^2*t)+1/(1-t))*((x-l)*(h-x))/(x*l*h) := by
      dsimp only [V,g,α,β]; field_simp [(sub_pos.mpr lh).ne',(sub_pos.mpr ht.2).ne',ht.1.ne']; ring
    have right : 0≤(1/(k^2*t)+1/(1-t))*((x-l)*(h-x))/(x*l*h) := by
      exact div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))) (by positivity)
    have a := mul_le_mul_of_nonneg_left (le_max_left (V t l) (V t h)) an
    have b := mul_le_mul_of_nonneg_left (le_max_right (V t l) (V t h)) bn
    change α*V t l≤α*W t at a; change β*V t h≤β*W t at b
    nlinarith only [a,b,chord,right,congrArg (fun z : ℝ => z*W t) sum]
  have swap : (A/t+B/(1-t))-(B/t+A/(1-t))=(A-B)*(1-2*t)/(t*(1-t)) := by
    field_simp; ring
  have identity : (W t-W (1/2))*(2*t*(1-t))=(A+B)*(1-2*t)^2+(A-B)*|1-2*t| := by
    rw [half]; dsimp only [W]; rw [(ends _).1,(ends _).2]; by_cases low : 0≤1-2*t
    · have order := sub_nonneg.mp (swap ▸ div_nonneg (mul_nonneg (sub_pos.mpr ab).le low) den.le)
      rw [abs_of_nonneg low,max_eq_right order]; field_simp; ring
    · have order := sub_nonpos.mp (swap ▸ div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ab).le (le_of_not_ge low)) den.le)
      rw [abs_of_neg (lt_of_not_ge low),max_eq_left order]; field_simp; ring
  have pos : 0<A+B := by linarith only [ab,pb]
  have n₁ := mul_nonneg pos.le (sq_nonneg (1-2*t))
  have n₂ := mul_nonneg (sub_pos.mpr ab).le (abs_nonneg (1-2*t))
  have weight : 0<2*t*(1-t) := by linarith only [den]
  have wle := sub_nonneg.mp ((mul_nonneg_iff_of_pos_right weight).mp (identity ▸ add_nonneg n₁ n₂))
  refine ⟨px,identity,wle,⟨?_,?_⟩⟩
  · intro eq; rw [eq,sub_self,zero_mul] at identity
    have val : (A+B)*(1-2*t)^2=0 := by linarith only [identity,n₁,n₂]
    have v := (mul_eq_zero.mp val).resolve_left pos.ne'
    linarith only [sq_eq_zero_iff.mp v]
  · rintro rfl; rfl

end InformationTheory
