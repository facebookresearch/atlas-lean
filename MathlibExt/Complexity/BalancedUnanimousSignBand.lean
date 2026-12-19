/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Unanimous signs from two balanced classes have a sharp skew cap and a fourth-vote inverse.**
The two conditional signed vote means are $-x,y$ with $0<x,y<1$. Draw one class per panel;
its probability is chosen so the unconditional signed mean is zero. Votes are independent
within that class. Keep only whether a unanimous panel favors the positive sign, not its
class or the frequency of retained panels. For a prescribed positive three-voter signed mean
$k$, a variance $v$ fits exactly when $v>0$ and $v^2+(3k-1)v+k<0$. Thus some model fits
exactly when $k<1/9$. Across that band the four-voter signed mean strictly decreases with
variance, and the triple and quadruple readings together fix both class means.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent sampling on a finite
positive alphabet. The consensus-only sign audit is proved here. -/
theorem balanced_unanimous_sign_band (k : ℝ) (pk : 0 < k) :
    let ok := fun x y : ℝ => x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (0:ℝ) 1
    let A := fun x y : ℝ => x*y*(y-x)/(1+3*(x*y))
    let B := fun x y : ℝ => 4*x*y*(y-x)/(1+6*x*y+x*y*((y-x)^2+x*y))
    let band := fun v : ℝ => 0<v ∧ v^2+(3*k-1)*v+k<0
    (∀ v,(∃ x y,ok x y ∧ A x y=k ∧ x*y=v) ↔ band v) ∧
      ((∃ v,band v) ↔ k<1/9) ∧
        ∀ x y X Y,ok x y → ok X Y → A x y=k → A X Y=k →
          (x*y<X*Y → B X Y<B x y) ∧ (B x y=B X Y ↔ x=X ∧ y=Y) := by
  intro ok A B band
  have solve v (pv : 0<v) d (dp : 0<d) (room : d<1-v) :
      ∃ x y,ok x y ∧ x*y=v ∧ y-x=d := by
    let z := sqrt (d^2+4*v); have sq : z^2=d^2+4*v := sq_sqrt (by positivity)
    have pos : 0<z := sqrt_pos.mpr (by positivity)
    have dz : d<z := (sq_lt_sq₀ dp.le pos.le).mp (by linarith only [sq,pv])
    have d1 : d<1 := by linarith only [room,pv]
    have up : z<2-d := (sq_lt_sq₀ pos.le (by linarith only [d1])).mp (by nlinarith only [room,sq])
    refine ⟨(z-d)/2,(z+d)/2,⟨⟨by linarith only [dz],by linarith only [up,dp]⟩,
      ⟨by linarith only [pos,dp],by linarith only [up]⟩⟩,by nlinarith only [sq],by ring⟩
  have triple x y (h : ok x y) (eq : A x y=k) : x*y*(y-x)=k*(1+3*(x*y)) :=
    (div_eq_iff (by have := mul_pos h.1.1 h.2.1; positivity)).mp eq
  refine ⟨?_,?_,?_⟩
  · intro v; constructor
    · rintro ⟨x,y,h,eq,rfl⟩; have e := triple _ _ h eq; have pv := mul_pos h.1.1 h.2.1
      have room : y-x<1-x*y := by
        nlinarith only [mul_pos (add_pos zero_lt_one h.1.1) (sub_pos.mpr h.2.2)]
      exact ⟨pv,by nlinarith only [e,mul_lt_mul_of_pos_left room pv]⟩
    · rintro ⟨pv,cut⟩; let d := k*(1+3*v)/v
      have pd : 0<d := by dsimp only [d]; positivity
      have ed : d*v=k*(1+3*v) := div_mul_cancel₀ _ pv.ne'
      have room : d<1-v := (div_lt_iff₀ pv).mpr (by nlinarith only [cut])
      obtain ⟨x,y,h,m,t⟩ := solve _ pv _ pd room
      exact ⟨x,y,h,by dsimp only [A]; rw [m,t]; apply (div_eq_iff
        (by positivity)).mpr; linear_combination ed,m⟩
  · constructor
    · rintro ⟨v,pv,cut⟩; by_contra! no
      nlinarith only [sq_nonneg (3*v-1),cut,mul_nonneg (sub_nonneg.mpr no)
        (by positivity : 0≤1+3*v)]
    · intro cut; exact ⟨1/3,by norm_num,by nlinarith only [cut]⟩
  · have order x y X Y (h : ok x y) (H : ok X Y) (e : A x y=k) (E : A X Y=k)
        (lt : x*y<X*Y) : B X Y<B x y := by
      let v := x*y; let w := X*Y; let d := y-x; let f := Y-X
      have pv : 0<v := mul_pos h.1.1 h.2.1; have pw : 0<w := mul_pos H.1.1 H.2.1
      have t : v*d=k*(1+3*v) := triple _ _ h e; have u : w*f=k*(1+3*w) := triple _ _ H E
      have pd : 0<d := pos_of_mul_pos_right (t ▸ mul_pos pk (by positivity)) pv.le
      have f1 : f<1 := by dsimp only [f]; linarith only [H.2.2,H.1.1]
      have d1 : d<1 := by dsimp only [d]; linarith only [h.2.2,h.1.1]
      have df : d*f<1 := (mul_lt_mul_of_pos_left f1 pd).trans_le (by simpa using d1.le)
      change 4*X*Y*f/(1+6*X*Y+w*(f^2+w))<4*x*y*d/(1+6*x*y+v*(d^2+v))
      rw [show 4*X*Y*f=4*(w*f) by dsimp only [w]; ring,
        show 4*x*y*d=4*(v*d) by dsimp only [v]; ring,u,t]
      rw [show 6*X*Y=6*w by dsimp only [w]; ring,
        show 6*x*y=6*v by dsimp only [v]; ring]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have adjust : w*f^2*(1+3*v)-v*d^2*(1+3*w)= -(w-v)*d*f := by
        linear_combination (f+d)*((1+3*v)*u-(1+3*w)*t)
      have z : 0<3+v+w+3*v*w-d*f := by nlinarith only [df,pv,pw,mul_pos pv pw]
      nlinarith only [mul_pos (mul_pos (by norm_num : (0:ℝ)<4) pk) (mul_pos (sub_pos.mpr lt) z),
        congrArg (fun a : ℝ => 4*k*a) adjust]
    intro x y X Y h H e E; refine ⟨order _ _ _ _ h H e E,?_⟩; constructor
    · intro eq; have same : x*y=X*Y := by
        rcases lt_trichotomy (x*y) (X*Y) with l|l|l
        · exact ((order _ _ _ _ h H e E l).ne' eq).elim
        · exact l
        · exact ((order _ _ _ _ H h E e l).ne eq).elim
      have a := triple _ _ h e; have b := triple _ _ H E; rw [←same] at b
      have diff := mul_left_cancel₀ (mul_pos h.1.1 h.2.1).ne' (a.trans b.symm)
      have z := (mul_eq_zero.mp (show
        (x-X)*(y+X)=0 by linear_combination same-X*diff)).resolve_right
        (add_pos h.2.1 H.1.1).ne'
      exact ⟨sub_eq_zero.mp z,by linarith only [z,diff]⟩
    · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Probability
