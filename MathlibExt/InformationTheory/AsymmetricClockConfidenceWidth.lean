/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Shortest fixed margins for a difference of two exponential delays.**
Two independent one-sided timing errors have rates $a,b>0$. Their difference is added to
a target offset. Put lower and upper error margins $l,r\ge0$ around zero. At a prescribed
noncoverage level $0<\alpha<1$, the least possible total margin is
$-\log(\alpha)(1/a+1/b)$. The only attaining margins satisfy
$l=-\log(\alpha)/b$ and $r=-\log(\alpha)/a$. Thus the optimum equalizes the two endpoint
densities, not the two tail probabilities unless $a=b$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observation laws).
Proved here: the tail probabilities and the unique optimal allocation of the two margins.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem asymmetric_clock_confidence_width (a b α : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Ioo 0 1) :
    let tail := fun u v x : ℝ => ∫ t : ℝ in Ioi 0,v*exp (-v*t)*exp (-u*(t+x))
    let miss := fun l r => tail b a l+tail a b r
    let l₀ := -log α/b; let r₀ := -log α/a
    (∀ x : ℝ,tail a b x=b/(a+b)*exp (-a*x) ∧ tail b a x=a/(a+b)*exp (-b*x)) ∧
      0<l₀ ∧ 0<r₀ ∧ miss l₀ r₀=α ∧ ∀ l r : ℝ,miss l r≤α →
        l₀+r₀≤l+r ∧ (l₀+r₀=l+r ↔ l=l₀ ∧ r=r₀) := by
  intro tail miss l₀ r₀
  have ta u v (up : 0<u) (vp : 0<v) x : tail u v x=v/(u+v)*exp (-u*x) := by
    dsimp only [tail]; have pt t : v*exp (-v*t)*exp (-u*(t+x))=
        (v*exp (-u*x))*exp (-(u+v)*t) := by
      rw [mul_assoc,←exp_add,mul_assoc,←exp_add]; congr 2; ring
    simp_rw [pt]; rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos up vp))]
    rw [mul_zero,exp_zero,neg_div_neg_eq]; ring
  have formula l r : miss l r=(a*exp (-b*l)+b*exp (-a*r))/(a+b) := by
    dsimp only [miss]; rw [ta b a hb ha,ta a b ha hb,add_comm b a]; ring
  have e₁ : -b*l₀=log α := by dsimp only [l₀]; field_simp
  have e₂ : -a*r₀=log α := by dsimp only [r₀]; field_simp
  have ap := hα.1; have logn := log_neg ap hα.2; have pos := add_pos ha hb
  refine ⟨fun x => ⟨ta a b ha hb x,by rw [ta b a hb ha,add_comm b a]⟩,
    div_pos (neg_pos.mpr logn) hb,div_pos (neg_pos.mpr logn) ha,?_,?_⟩
  · rw [formula,e₁,e₂,exp_log ap]; field_simp
  · intro l r bound; rw [formula,div_le_iff₀ pos] at bound
    let u := -b*(l-l₀); let v := -a*(r-r₀)
    have eu : exp (-b*l)=α*exp u := by
      rw [←exp_log ap,←exp_add]; congr 1; dsimp only [u]; linarith only [e₁]
    have ev : exp (-a*r)=α*exp v := by
      rw [←exp_log ap,←exp_add]; congr 1; dsimp only [v]; linarith only [e₂]
    rw [eu,ev] at bound
    have total : a*exp u+b*exp v≤a+b := by
      apply (mul_le_mul_iff_right₀ ap).mp; linarith only [bound]
    have lu := mul_le_mul_of_nonneg_left (add_one_le_exp u) ha.le
    have lv := mul_le_mul_of_nonneg_left (add_one_le_exp v) hb.le
    have weighted : a*u+b*v≤0 := by linarith only [lu,lv,total]
    have val : a*u+b*v= -(a*b)*((l+r)-(l₀+r₀)) := by dsimp only [u,v]; ring
    have lin : 0≤(a*b)*((l+r)-(l₀+r₀)) := by linarith only [weighted,val]
    have len := nonneg_of_mul_nonneg_right lin (mul_pos ha hb)
    refine ⟨sub_nonneg.mp len,⟨?_,?_⟩⟩
    · intro eq; have same : u=0 := by
        by_contra ne; have strict := mul_lt_mul_of_pos_left (add_one_lt_exp ne) ha
        rw [eq,sub_self,mul_zero] at val; linarith only [strict,lv,total,val]
      have lz := (mul_eq_zero.mp same).resolve_left (neg_ne_zero.mpr hb.ne')
      exact ⟨sub_eq_zero.mp lz,by linarith only [eq,lz]⟩
    · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
