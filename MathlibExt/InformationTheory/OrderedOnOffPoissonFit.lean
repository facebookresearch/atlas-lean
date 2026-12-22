/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Fitting a nonnegative source rate against a Poisson background exposure.**
Two positive observed count rates $a,b$ come from an on-source exposure of duration $u$
and a blank exposure of duration $v$. Constrain the fitted on-source rate to be at least
the fitted background rate. If $a\ge b$, the two empirical rates are the unique fit; if
$a<b$, both fitted rates equal the pooled count divided by total exposure. For any
admissible fit the log-likelihood deficit is the sum of two nonnegative log-tangent
remainders plus a linear penalty for a positive fitted signal when the constraint binds.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson observations).
Proved here: the ordered two-exposure fit, its uniqueness and its exact deficit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ordered_on_off_poisson_fit (a b u v : ℝ) (ap : 0 < a) (bp : 0 < b)
    (up : 0 < u) (vp : 0 < v) :
    let m := (u*a+v*b)/(u+v); let X := if b≤a then a else m; let Y := if b≤a then b else m
    let P := if b≤a then 0 else u*(m-a)/m
    let F := fun x y : ℝ => u*(a*log x-x)+v*(b*log y-y)
    let K := fun z : ℝ => z-1-log z
    0<Y ∧ Y≤X ∧ (X-Y=max 0 (a-b)) ∧ ∀ x y : ℝ,0<y → y≤x →
      F X Y-F x y=u*a*K (x/X)+v*b*K (y/Y)+P*(x-y) ∧ F x y≤F X Y ∧
      (F x y=F X Y ↔ x=X ∧ y=Y) := by
  intro m X Y P F K
  have mp : 0<m := div_pos (add_pos (mul_pos up ap) (mul_pos vp bp)) (add_pos up vp)
  have mass : m*(u+v)=u*a+v*b := div_mul_cancel₀ _ (add_pos up vp).ne'
  have order : 0<Y ∧ Y≤X ∧ 0≤P ∧ X-Y=max 0 (a-b) := by
    by_cases h : b≤a
    · simp [X,Y,P,h,bp]
    · have le : a≤m := (le_div_iff₀ (add_pos up vp)).mpr (by
        nlinarith only [mul_nonneg vp.le (sub_nonneg.mpr (le_of_not_ge h))])
      have diff := div_nonneg (mul_nonneg up.le (sub_nonneg.mpr le)) mp.le
      simp [X,Y,P,h,mp,max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),diff]
  obtain ⟨yp,ord,pen,level⟩ := order; have xp := yp.trans_le ord
  have kt z (p : 0<z) : 0≤K z ∧ (K z=0 ↔ z=1) := by
    have le := log_le_sub_one_of_pos p; refine ⟨sub_nonneg.mpr le,⟨?_,?_⟩⟩
    · intro eq; by_contra ne; have lt := log_lt_sub_one_of_pos p ne
      dsimp only [K] at eq; linarith only [lt,eq]
    · rintro rfl; simp [K]
  refine ⟨yp,ord,level,?_⟩; intro x y ypos yx; have xpos := ypos.trans_le yx
  have gap : F X Y-F x y=u*a*K (x/X)+v*b*K (y/Y)+P*(x-y) := by
    dsimp only [F,K]; rw [log_div xpos.ne' xp.ne',log_div ypos.ne' yp.ne']
    by_cases h : b≤a
    · simp only [X,Y,P,h,ite_true,zero_mul,add_zero]; field_simp; ring
    · simp only [X,Y,P,h,ite_false]; generalize hm : m=z at mp mass ⊢
      field_simp [mp.ne']; linear_combination (y-z)*mass
  have kx := kt _ (div_pos xpos xp); have ky := kt _ (div_pos ypos yp)
  have ux := mul_pos up ap; have vy := mul_pos vp bp
  have extra := mul_nonneg pen (sub_nonneg.mpr yx)
  have i := mul_nonneg ux.le kx.1; have j := mul_nonneg vy.le ky.1
  refine ⟨gap,by linarith only [gap,i,j,extra],⟨?_,?_⟩⟩
  · intro eq; have za : u*a*K (x/X)=0 := by linarith only [eq,gap,i,j,extra]
    have ka := (mul_eq_zero.mp za).resolve_left ux.ne'
    have zb : v*b*K (y/Y)=0 := by linarith only [eq,gap,i,j,extra]
    have kb := (mul_eq_zero.mp zb).resolve_left vy.ne'
    exact ⟨(div_eq_one_iff_eq xp.ne').mp (kx.2.mp ka),(div_eq_one_iff_eq yp.ne').mp (ky.2.mp kb)⟩
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
