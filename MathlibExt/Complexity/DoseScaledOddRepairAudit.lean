/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Two unequal sites prevent cancellation in a dose-scaled sign repair audit.**
Four independent error signs have known relative negative odds $x,y,z,w>0$, with $x\ne y$,
multiplied by an unknown positive common scale $t$. Reverse the whole word with one
unknown positive chance if exactly one sign is negative, and another if exactly three are
negative. Measure half the drop in each of the first two singleton means from the unrepaired
baseline. At a known second odds dose $b>1$ measure the same drops. The readings determine
both repair chances and the scale. More precisely, the first two drops fix the effective
one-error and three-error weights. For each named second-dose probe its numerator is then
fixed: if zero it cannot distinguish any baseline-compatible models; otherwise that probe
alone fixes all three parameters. The two numerators cannot both vanish. The algebra
permits positive real repair weights; physical probabilities are at most one. The regression
realizes exact cancellation at one probe for two fully interior mechanisms.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, relates parity observations to noise. The two-dose
selective repair calibration is derived here. -/
theorem dose_scaled_odd_repair_audit (x y z w b t T f g F G : ℝ)
    (odds : 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w) (distinct : x ≠ y) (dose : 1 < b)
    (live : 0 < t ∧ 0 < T ∧ 0 < f ∧ 0 < g ∧ 0 < F ∧ 0 < G) :
    let Z := fun t : ℝ => (1+t*x)*(1+t*y)*(1+t*z)*(1+t*w)
    let L := y+z+w-x; let M := x+z+w-y
    let l := x*z*w+x*y*w+x*y*z-y*z*w; let m := y*z*w+x*y*w+x*y*z-x*z*w
    let mix := fun a c : ℝ => (a*L-c*l,a*M-c*m)
    let read := fun t f g : ℝ => mix (f*t/Z t) (g*t^3/Z t)
    let nextNum := mix (b*(f*t/Z t)) (b^3*(g*t^3/Z t))
    (read t f g=read T F G ↔ f*t/Z t=F*T/Z T ∧ g*t^3/Z t=G*T^3/Z T) ∧
      (nextNum.1≠0 ∨ nextNum.2≠0) ∧
      (read t f g=read T F G →
        (((read (b*t) f g).1=(read (b*T) F G).1 ↔ nextNum.1=0 ∨ t=T) ∧
         ((read (b*t) f g).2=(read (b*T) F G).2 ↔ nextNum.2=0 ∨ t=T) ∧
         (read (b*t) f g=read (b*T) F G ↔ t=T ∧ f=F ∧ g=G))) := by
  intro Z L M l m mix read num
  obtain ⟨px,py,pz,pw⟩ := odds; obtain ⟨pt,pT,pf,pg,pF,pG⟩ := live
  have pb := zero_lt_one.trans dose
  have nz a (h : 0<a) : 0<Z a := by dsimp only [Z]; positivity
  have det : L*m-M*l≠0 := by
    have id : L*m-M*l=2*(y-x)*(z+w)*(z*w+x*y) := by dsimp only [L,M,l,m]; ring
    rw [id]; exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr distinct.symm))
      (add_pos pz pw).ne') (add_pos (mul_pos pz pw) (mul_pos px py)).ne'
  have invert a c A C : mix a c=mix A C ↔ a=A ∧ c=C := by
    dsimp only [mix]; rw [Prod.mk.injEq]; constructor
    · rintro ⟨u,v⟩; constructor
      · apply mul_right_cancel₀ det; linear_combination m*u-l*v
      · apply mul_right_cancel₀ det; linear_combination M*u-L*v
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  have one := invert (f*t/Z t) (g*t^3/Z t) (F*T/Z T) (G*T^3/Z T)
  have nonzero : num.1≠0 ∨ num.2≠0 := by
    by_contra! h; have e : num=mix 0 0 := by apply Prod.ext <;> simp [mix,h.1,h.2]
    have a := ((invert ..).mp e).1; exact (mul_pos pb (div_pos (mul_pos pf pt) (nz t pt))).ne' a
  let ratio := fun t : ℝ => Z t/Z (b*t)
  have form (u f g : ℝ) (pu : 0<u) :
      read (b*u) f g=(ratio u*(mix (b*(f*u/Z u)) (b^3*(g*u^3/Z u))).1,
        ratio u*(mix (b*(f*u/Z u)) (b^3*(g*u^3/Z u))).2) := by
    dsimp only [mix,read,ratio]; congr 1 <;> field_simp [(nz u pu).ne',(nz _ (mul_pos pb pu)).ne']
  have decreasing : StrictAntiOn ratio (Ioi 0) := by
    intro u pu v pv uv; change 0<u at pu; change 0<v at pv
    let arm := fun a u : ℝ => (1+a*u)/(1+a*(b*u))
    have pos a (a0 : 0<a) : 0<arm a v := div_pos (by positivity) (by positivity)
    have before a (a0 : 0<a) : arm a v<arm a u := by
      apply (div_lt_div_iff₀ (by positivity : 0<1+a*(b*v)) (by positivity : 0<1+a*(b*u))).mpr
      nlinarith only [mul_pos (mul_pos a0 (sub_pos.mpr dose)) (sub_pos.mpr uv)]
    have expand k : ratio k=arm x k*arm y k*arm z k*arm w k := by
      dsimp only [ratio,Z,arm]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [expand,expand]
    exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_of_nonneg'
      (before x px) (before y py).le (pos y py) ((pos x px).trans (before x px)).le)
      (before z pz).le (pos z pz) (mul_nonneg ((pos x px).trans (before x px)).le
        ((pos y py).trans (before y py)).le)) (before w pw).le (pos w pw)
      (by positivity [show 0<arm x u from (pos x px).trans (before x px),
        show 0<arm y u from (pos y py).trans (before y py),
        show 0<arm z u from (pos z pz).trans (before z pz)])
  refine ⟨one,nonzero,?_⟩; intro h; obtain ⟨u,v⟩ := one.mp h
  have right := form T F G pT; rw [←u,←v] at right
  change read (b*T) F G=(ratio T*num.1,ratio T*num.2) at right
  have left := form t f g pt
  change read (b*t) f g=(ratio t*num.1,ratio t*num.2) at left
  have iff (d : ℝ) : ratio t*d=ratio T*d ↔ d=0 ∨ t=T := by
    constructor
    · intro e; by_cases z : d=0; · exact Or.inl z
      exact Or.inr (decreasing.injOn pt pT (mul_right_cancel₀ z e))
    · rintro (rfl|rfl) <;> ring
  rw [left,right]; refine ⟨iff _,iff _,?_⟩; rw [Prod.mk.injEq,iff,iff]; constructor
  · rintro ⟨a,c⟩; have eq := nonzero.elim (fun e => a.resolve_left e) (fun e => c.resolve_left e)
    subst T; rw [div_left_inj₀ (nz _ pt).ne'] at u v
    exact ⟨rfl,mul_right_cancel₀ pt.ne' u,mul_right_cancel₀ (pow_ne_zero 3 pt.ne') v⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨Or.inr rfl,Or.inr rfl⟩

end MathlibExt.Probability
