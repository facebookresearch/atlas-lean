/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Dyadic denominators in a rational Mordell orbit -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine
private abbrev E (k : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,k⟩
local notation "v₂" => padicValRat 2
private abbrev slope (x y : ℚ) := 3*x^2/(2*y)
private def twice (z : ℚ × ℚ) : ℚ × ℚ :=
  let s := slope z.1 z.2; let x := s^2-2*z.1; (x,s*(z.1-x)-z.2)
private def seq : ℕ → ℚ × ℚ
  | 0 => (-7/4,19/8)
  | n+1 => twice (seq n)
private lemma subtract {a b : ℚ} (a0 : a ≠ 0) (b0 : b ≠ 0) (lt : v₂ a < v₂ b) :
    a-b≠0 ∧ v₂ (a-b)=v₂ a := by
  have ne : a-b≠0 := fun h ↦ lt.ne (congrArg v₂ (sub_eq_zero.mp h))
  have m := padicValRat.add_eq_min (p:=2) (q:=a) (r:= -b) (by simpa [sub_eq_add_neg] using ne)
    a0 (neg_ne_zero.mpr b0) (by rw [padicValRat.neg]; exact lt.ne)
  exact ⟨ne,by rwa [padicValRat.neg,min_eq_left lt.le,← sub_eq_add_neg] at m⟩
private lemma valTwo : v₂ 2=1 := padicValRat.self (by decide)
private lemma valFour : v₂ 4=2 := by rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow,valTwo]; rfl
private lemma valEight : v₂ 8=3 := by rw [show (8:ℚ)=2^3 by norm_num,padicValRat.pow,valTwo]; rfl
private lemma oddVal (n : ℕ) (h : ¬2∣n) : v₂ (n:ℚ)=0 := by
  rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd h]; rfl
private lemma v3 : v₂ 3=0 := oddVal 3 (by decide)
private lemma v7 : v₂ 7=0 := oddVal 7 (by decide)
private lemma v19 : v₂ 19=0 := oddVal 19 (by decide)
private lemma orders (n : ℕ) : (seq n).1≠0 ∧ (seq n).2≠0 ∧
    v₂ (seq n).1= -2*(n+1:ℤ) ∧ v₂ (seq n).2= -3*(n+1:ℤ) := by
  induction n with
  | zero =>
    change (-7/4:ℚ)≠0 ∧ (19/8:ℚ)≠0 ∧ _ ∧ _; refine ⟨by norm_num,by norm_num,?_,?_⟩
    · change v₂ (-7/4)=_
      rw [padicValRat.div (by norm_num) (by norm_num),padicValRat.neg,v7,valFour]; norm_num
    · change v₂ (19/8)=_; rw [padicValRat.div (by norm_num) (by norm_num),v19,valEight]; norm_num
  | succ n ih =>
    obtain ⟨X,Y,V,W⟩ := ih; let x := (seq n).1; let y := (seq n).2; let s := slope x y
    change x≠0 at X; change y≠0 at Y; change v₂ x=_ at V; change v₂ y=_ at W
    have s0 : s≠0 :=
      div_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 X)) (mul_ne_zero (by decide) Y)
    have sv : v₂ s= -(n+1:ℤ)-1 := by
      change padicValRat 2 (3*x^2/(2*y))=_
      rw [padicValRat.div (mul_ne_zero (by decide) (pow_ne_zero 2 X)) (mul_ne_zero (by decide) Y),
        padicValRat.mul (by decide) (pow_ne_zero 2 X),padicValRat.mul (by decide) Y,padicValRat.pow,
        v3,valTwo]; omega
    have v2x : v₂ (2*x)=1+v₂ x := by rw [padicValRat.mul (by decide : (2:ℚ)≠0) X,valTwo]
    have S2 : v₂ (s^2)=2*v₂ s := padicValRat.pow _
    have U := subtract (pow_ne_zero 2 s0) (mul_ne_zero (by decide) X)
      (show v₂ (s^2)<v₂ (2*x) by rw [S2,sv,v2x]; omega)
    let t := s^2-2*x
    have H : v₂ t= -2*(n+1:ℤ)-2 := by rw [show v₂ t=v₂ (s^2) from U.2,S2,sv]; ring
    have T := subtract U.1 X (show v₂ t<v₂ x by rw [H]; omega)
    have N : x-t≠0 := by intro q; apply T.1; change t-x=0; linear_combination -q
    have Z : v₂ (x-t)=v₂ t := by rw [← neg_sub t x,padicValRat.neg]; exact T.2
    have st : v₂ (s*(x-t))=v₂ s+v₂ t := by rw [padicValRat.mul s0 N,Z]
    have J := subtract (mul_ne_zero s0 N) Y (show v₂ (s*(x-t))<v₂ y by rw [st,sv,H]; omega)
    refine ⟨U.1,J.1,?_,?_⟩
    · change v₂ t=_; rw [H]; push_cast; ring
    · change v₂ (s*(x-t)-y)=_; rw [J.2,st,sv,H]; push_cast; ring
private lemma double {k x y : ℚ} (h : (E k).Nonsingular x y) (Y : y ≠ 0) :
    ∃ H : (E k).Nonsingular (twice (x,y)).1 (twice (x,y)).2,
      Point.some _ _ h+Point.some _ _ h=Point.some _ _ H := by
  have ne : y≠(E k).negY x y := by
    simp only [negY,zero_mul,sub_zero,ne_eq]; intro h; apply Y; linarith
  have eq := Point.add_self_of_Y_ne (h₁:=h) ne
  have S : (E k).slope x x y y=slope x y := by
    rw [slope_of_Y_ne rfl ne]; simp [negY,slope]; ring
  have a : (E k).addX x x ((E k).slope x x y y)=(twice (x,y)).1 := by
    rw [S]; simp [twice,addX]; ring
  have b : (E k).addY x x y ((E k).slope x x y y)=(twice (x,y)).2 := by
    rw [S]; simp [twice,addY,negY,addX]; ring
  generalize_proofs H at eq; exact ⟨a ▸ b ▸ H,by simpa only [a,b] using eq⟩
private lemma base : (E 11).Nonsingular (-7/4) (19/8) := by
  rw [nonsingular_iff,equation_iff]; norm_num [E]
private lemma base' : (E 704).Nonsingular (-7) 19 := by
  rw [nonsingular_iff,equation_iff]; norm_num [E]
private noncomputable def p : (E 11).Point := Point.some _ _ base
private noncomputable def q : (E 704).Point := Point.some _ _ base'
private lemma doubles (n : ℕ) :
    (∃ H : (E 11).Nonsingular (seq n).1 (seq n).2, 2^n • p=Point.some _ _ H) ∧
    (∃ H : (E 704).Nonsingular (4*(seq n).1) (8*(seq n).2), 2^n • q=Point.some _ _ H) := by
  induction n with
  | zero =>
    exact ⟨⟨base,by simp [p,seq]⟩,⟨by convert base' using 1 <;> norm_num [seq],by
      rw [pow_zero,one_nsmul, q,Point.some.injEq]; norm_num [seq]⟩⟩
  | succ n ih =>
    obtain ⟨⟨H,A⟩,⟨H',B⟩⟩ := ih; have y0 := (orders n).2.1
    obtain ⟨V,U⟩ := double H y0; obtain ⟨V',U'⟩ := double H' (mul_ne_zero (by decide) y0)
    simp only [show 2^(n+1)=2^n+2^n by ring,add_nsmul,A,B]; refine ⟨⟨V,U⟩,?_⟩
    let x := (seq n).1; let y := (seq n).2
    have e : twice (4*x,8*y)=(4*(twice (x,y)).1,8*(twice (x,y)).2) := by
      have s : slope (4*x) (8*y)=2*slope x y := by dsimp [slope]; field_simp; ring
      apply Prod.ext <;> dsimp only [twice,Prod.fst,Prod.snd] <;> rw [s] <;> ring
    have X := congrArg Prod.fst e; have Y := congrArg Prod.snd e
    change (twice (4*x,8*y)).1=4*(seq (n+1)).1 at X
    change (twice (4*x,8*y)).2=8*(seq (n+1)).2 at Y
    change (E 704).Nonsingular (twice (4*x,8*y)).1 (twice (4*x,8*y)).2 at V'
    have Z : (E 704).Nonsingular (4*(seq (n+1)).1) (8*(seq (n+1)).2) := by rwa [← X,← Y]
    refine ⟨Z,U'.trans ?_⟩; rw [Point.some.injEq]; exact ⟨X,Y⟩

/-- **The point $(-7/4,19/8)$ on $y^2=x^3+11$ has a dyadic doubling orbit.**
Let $P=(-7/4,19/8)$ on $y^2=x^3+11$ and $Q=(-7,19)$ on $Y^2=X^3+704$. Then $P$ has infinite
order and the points $[2^n]P$ are pairwise distinct. For every integer $n\ge0$, the affine
points $[2^n]P=(x,y)$ and $[2^n]Q=(4x,8y)$ have $2$-adic valuation pairs $(-2(n+1),-3(n+1))$
and $(-2n,-3n)$ respectively. In particular the abscissa $4x$ of $[2^n]Q$ is an integer
exactly when $n=0$.

Source: Keith Conrad, [*Examples of Mordell’s Equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf),
UConn expository notes, Remark 2.9, p. 5, and §4, pp. 10, 12, for these points, the scaling and
the infinitude of rational points. The doubling orbit is derived here. -/
public theorem the_dyadic_denominators_of_a_doubling_orbit_on_the_mordell_curve_of_constant_eleven :
    let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,11⟩
    let F : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,704⟩
    ∃ (h : E.Nonsingular (-7/4) (19/8)) (k : F.Nonsingular (-7) 19),
      let P := Point.some _ _ h; let Q := Point.some _ _ k
      ¬IsOfFinAddOrder P ∧ Function.Injective (fun n : ℕ ↦ 2^n • P) ∧
      ∀ n : ℕ, ∃ (x y : ℚ) (a : E.Nonsingular x y) (b : F.Nonsingular (4*x) (8*y)),
        2^n • P=Point.some x y a ∧ 2^n • Q=Point.some (4*x) (8*y) b ∧
        padicValRat 2 x= -2*(n+1:ℤ) ∧ padicValRat 2 y= -3*(n+1:ℤ) ∧
        padicValRat 2 (4*x)= -2*n ∧ padicValRat 2 (8*y)= -3*n ∧
        ((∃ z : ℤ, (z:ℚ)=4*x) ↔ n=0) := by
  have inject : Function.Injective (fun n : ℕ ↦ 2^n • p) := by
    intro a b H; obtain ⟨h,A⟩ := (doubles a).1; obtain ⟨k,B⟩ := (doubles b).1
    change 2^a • p=2^b • p at H; rw [A,B,Point.some.injEq] at H; have V := congrArg v₂ H.1
    rw [(orders a).2.2.1,(orders b).2.2.1] at V; omega
  refine ⟨base,base',?_,inject,?_⟩
  · intro F; let m := addOrderOf p; have pos : 0<m := F.addOrderOf_pos
    let f (n : ℕ) : Fin m := ⟨2^n%m,Nat.mod_lt _ pos⟩
    have I : Function.Injective f := by
      intro a b H; apply inject; have X := congrArg Fin.val H
      exact (mod_addOrderOf_nsmul p _).symm.trans
        ((congrArg (· • p) X).trans (mod_addOrderOf_nsmul p _))
    exact Finite.false (Finite.of_injective f I)
  · intro n; obtain ⟨⟨A,B⟩,⟨C,D⟩⟩ := doubles n; obtain ⟨X,Y,R,S⟩ := orders n
    have four : v₂ (4*(seq n).1)= -2*n := by
      rw [padicValRat.mul (by decide : (4:ℚ)≠0) X,valFour,R]; ring
    have eight : v₂ (8*(seq n).2)= -3*n := by
      rw [padicValRat.mul (by decide : (8:ℚ)≠0) Y,valEight,S]; ring
    refine ⟨_,_,A,C,B,D,R,S,four,eight,?_⟩; constructor
    · rintro ⟨z,Z⟩; rw [← Z,padicValRat.of_int] at four; omega
    · rintro rfl; exact ⟨-7,by norm_num [seq]⟩

end MetaMathlibExt
