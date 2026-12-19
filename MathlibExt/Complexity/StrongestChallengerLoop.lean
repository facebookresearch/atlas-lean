/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A three-challenger replacement loop

Intended reading of `strongest_challenger_loop` (not formalized here). Three contestants have
positive ordered strengths, and in each independent bout the winner is drawn in proportion to
strength after the challenger's strength is multiplied by $(1+d)/(1-d)$ ($d=0$: no challenger
multiplier; $d=1$: the challenger always wins). Starting with the weakest, compare three
successive replacements in increasing cyclic order with three in the reverse order. With
$u,v$ the strength differences of adjacent ranks divided by their sums and $w$ the same
contrast for the two extreme strengths, the reverse path's excess probability divided by the
sum of the two path probabilities should reduce to `D u v d`, and $u=v=a$ to the middle
strength being the geometric mean of the extremes. This reduction is not proved in Lean.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set Real

private theorem peakFactor (b t x : ℝ) (pt : 0 < t) (ut : t < 1) (px : 0 ≤ x)
    (den : 0 < 1 - b * t ^ 2) (dx : 0 < 1 - b * x ^ 2)
    (root : 1 + (b - 3) * t ^ 2 + b * t ^ 4 = 0) :
    let H := fun s : ℝ => s*(1-s^2)/(1-b*s^2)
    H x≤H t ∧ (H x=H t ↔ x=t) := by
  intro H
  have eq : t*((t*(1-t^2))*(1-b*x^2)-(x*(1-x^2))*(1-b*t^2))=
      (x-t)^2*(t*(1-b*t^2)*x+1-t^2) := by linear_combination x*(t-x)*root
  have pos : 0<t*(1-b*t^2)*x+1-t^2 := by
    nlinarith only [mul_nonneg (mul_pos pt den).le px,
      mul_pos (sub_pos.mpr ut) (by linarith : 0<1+t)]
  have h : x≠t → H x<H t := by
    intro ne; apply (div_lt_div_iff₀ dx den).mpr
    have q := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos
    rw [←eq] at q; exact sub_pos.mp (pos_of_mul_pos_right q pt.le)
  by_cases same : x=t
  · simp [same]
  · exact ⟨(h same).le,iff_of_false (h same).ne same⟩

/-- **A three-challenger loop has one strongest directional bias.**
Let $0<a<1$ and put $w=2a/(1+a^2)$. For real $u,v,d$ let
$f=(1+du)(1+dv)(1-dw)$, $g=(1-du)(1-dv)(1+dw)$ and $D(u,v,d)=(f-g)/(f+g)$, and let
$t=\sqrt{(1+a^2)/(3-a^2)}$. Then $D(a,a,t)>0$ and $0<t<1$. Moreover, for all real
$u,v$ with $0\le u<1$ and $0\le v<1$ (so $u=0$ or $v=0$ is allowed) satisfying
$u+v=w(1+uv)$, and every $d$ with $0\le d\le 1$, we have $D(u,v,d)\le D(a,a,t)$, with
equality if and only if $u=v=a$ and $d=t$.

Source: the statement and its proof are derived here. -/
theorem strongest_challenger_loop (a : ℝ) (pa : 0 < a) (ua : a < 1) :
    let w := 2*a/(1+a^2)
    let D := fun (u v d : ℝ) =>
      let f := (1+d*u)*(1+d*v)*(1-d*w); let g := (1-d*u)*(1-d*v)*(1+d*w)
      (f-g)/(f+g)
    let t := sqrt ((1+a^2)/(3-a^2))
    0<D a a t ∧ t∈Ioo (0:ℝ) 1 ∧ ∀ u∈Ico (0:ℝ) 1,∀ v∈Ico (0:ℝ) 1,
      u+v=w*(1+u*v) → ∀ d∈Icc (0:ℝ) 1,
      D u v d≤D a a t ∧ (D u v d=D a a t ↔ u=a ∧ v=a ∧ d=t) := by
  intro w D t
  have aa : a^2<1 := by nlinarith only [mul_pos (sub_pos.mpr ua) (show 0<1+a by linarith)]
  have h1 : 0<1+a^2 := by positivity
  have h2 : 0<3-a^2 := by linarith
  have pw : 0<w := div_pos (by positivity) h1
  have uw : w<1 := (div_lt_one h1).mpr (by
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ua.ne)])
  have law : a+a=w*(1+a*a) := by dsimp only [w]; rw [←sq]; field_simp; ring
  have pt : 0<t := sqrt_pos.2 (div_pos h1 h2)
  have sq : t^2=(1+a^2)/(3-a^2) := sq_sqrt (div_pos h1 h2).le
  have ut : t<1 := by have h := (div_lt_one h2).mpr (show 1+a^2<3-a^2 by linarith); nlinarith
  let B := w^2-a^2*(1-w^2)
  have bb : B<1 := by
    have sw : w^2<1 := by nlinarith only [mul_pos (sub_pos.mpr uw) (show 0<1+w by linarith)]
    dsimp only [B]; nlinarith only [sw,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr sw.le)]
  have value : B=a^2*(3-a^2)/(1+a^2) := by dsimp only [B,w]; field_simp; ring
  have root : 1+(B-3)*t^2+B*t^4=0 := by rw [show t^4=(t^2)^2 by ring,sq,value]; field_simp; ring
  let den := fun (z d : ℝ) => 1-w^2*d^2+z*(1-w^2)*d^2
  have base (d : ℝ) (pd : 0≤d) (ud : d≤1) : 0<1-w^2*d^2 := by
    have h : w*d<1 := (mul_le_of_le_one_right pw.le ud).trans_lt uw
    nlinarith only [mul_pos (sub_pos.mpr h) (by nlinarith only [mul_nonneg pw.le pd] : 0<1+w*d)]
  have positive z d (pz : 0≤z) (pd : 0≤d) (ud : d≤1) : 0<den z d := by
    have sw := base 1 (by norm_num) le_rfl; dsimp only [den]
    nlinarith only [base d pd ud,mul_nonneg (mul_nonneg pz (by nlinarith only [sw] : 0≤1-w^2))
      (sq_nonneg d)]
  let score := fun (z d : ℝ) => w*d*(1-d^2)*z/den z d
  have reduced u v d (co : u+v=w*(1+u*v)) : D u v d=score (u*v) d := by
    dsimp only [D,score]; have num : (1+d*u)*(1+d*v)*(1-d*w)-(1-d*u)*(1-d*v)*(1+d*w)=
        2*(w*d*(1-d^2)*(u*v)) := by linear_combination 2*d*co
    have div : (1+d*u)*(1+d*v)*(1-d*w)+(1-d*u)*(1-d*v)*(1+d*w)=2*den (u*v) d := by
      dsimp only [den]; linear_combination -(2*w*d^2)*co
    rw [num,div]; exact mul_div_mul_left _ _ (by norm_num)
  have denom d : den (a*a) d=1-B*d^2 := by dsimp only [den,B]; ring
  have form d : D a a d=(w*a*a)*(d*(1-d^2)/(1-B*d^2)) := by
    rw [reduced _ _ _ law]; dsimp only [score]; rw [denom]; ring
  have tp := positive (a*a) t (mul_pos pa pa).le pt.le ut.le
  rw [denom] at tp
  have maxpos : 0<D a a t := by
    rw [form]; apply mul_pos (by positivity); apply div_pos _ tp
    exact mul_pos pt (by nlinarith only [mul_pos (sub_pos.mpr ut) (show 0<1+t by linarith)])
  refine ⟨maxpos,⟨pt,ut⟩,?_⟩; intro u hu v hv co d hd
  have side : 0<1-w*u := by nlinarith only [(mul_le_of_le_one_right pw.le hu.2.le).trans_lt uw]
  have balanced : (a*a-u*v)*(1-w*u)=(u-a)^2 := by
    have id : w*(1+a*a)=2*a := by linarith only [law]
    linear_combination -(u*co)-u*id
  have bound : u*v≤a*a := by
    by_contra! h; exact (mul_neg_of_neg_of_pos (sub_neg.mpr h) side).not_ge (balanced ▸ sq_nonneg _)
  have eqboth : u*v=a*a → u=a ∧ v=a := by
    intro e; rw [e,sub_self,zero_mul] at balanced; have same : u=a := by nlinarith only [balanced]
    rw [same] at e; exact ⟨same,mul_left_cancel₀ pa.ne' e⟩
  have monot : ∀ d∈Icc (0:ℝ) 1,D u v d≤D a a d := by
    intro d h; rw [reduced _ _ _ co,reduced _ _ _ law]
    apply (div_le_div_iff₀ (positive _ _ (mul_nonneg hu.1 hv.1) h.1 h.2)
      (positive _ _ (mul_pos pa pa).le h.1 h.2)).mpr
    have nd : 0≤1-d^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+d by linarith [h.1])]
    dsimp only [den]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg pw.le h.1) nd)
      (mul_nonneg (sub_nonneg.mpr bound) (base d h.1 h.2).le)]
  have pd := positive (a*a) d (mul_pos pa pa).le hd.1 hd.2; rw [denom] at pd
  have best := peakFactor B t d pt ut hd.1 tp pd root
  have fix : D a a d≤D a a t ∧ (D a a d=D a a t ↔ d=t) := by
    rw [form,form,mul_le_mul_iff_right₀ (by positivity),mul_right_inj' (by positivity)]; exact best
  refine ⟨(monot d hd).trans fix.1,?_⟩; constructor
  · intro e; have eqd := le_antisymm fix.1 (e ▸ monot d hd); have dt := fix.2.mp eqd; subst d
    have f : u*v=a*a := by
      apply le_antisymm bound; by_contra! short
      rw [reduced _ _ _ co,reduced _ _ _ law] at e
      have c := (div_eq_div_iff (positive _ _ (mul_nonneg hu.1 hv.1) pt.le ut.le).ne'
        (positive _ _ (mul_pos pa pa).le pt.le ut.le).ne').mp e
      dsimp only [den] at c
      have rest : 0<1-t^2 := by
        nlinarith only [mul_pos (sub_pos.mpr ut) (show 0<1+t by linarith)]
      have plus := mul_pos (mul_pos (mul_pos pw pt) rest)
        (mul_pos (sub_pos.mpr short) (base t pt.le ut.le))
      nlinarith only [c,plus]
    exact ⟨(eqboth f).1,(eqboth f).2,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
