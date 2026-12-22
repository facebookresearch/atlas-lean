/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The least square loss to a nearest observation can favor two separated absolute guesses.**
For any integer panel size $n\ge3$, each independent observation takes the values $-1,0,1$,
with probability $0<p<1/2$ at each extreme. A single real guess pays its squared distance
to the nearest panel member. Put $L=(2p)^n-2p^n$ and $U=1-(1-p)^n-p^n$. Exactly the
absolute guess $L$ minimizes risk if $(2^n-3)p^n<(1-p)^n$. The reversed strict inequality
selects exactly $U$, and equality gives both distinct positive absolute guesses. Thus a tie
is not resolved by averaging two minimizing guesses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent sampling on a finite
positive alphabet. The nearest-sample decision frontier is proved here. -/
theorem nearest_panel_guess_jump (n : ℕ) (size : 3 ≤ n) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    let L := (2*p)^n-2*p^n; let U := 1-(1-p)^n-p^n
    let c := (2*p)^n
    let R := fun x : ℝ => if |x|≤1/2 then x^2-2*L*|x|+c else x^2-2*U*|x|+c+U-L
    let a := ((2:ℝ)^n-3)*p^n; let b := (1-p)^n
    0<L ∧ L<U ∧ ∀ x : ℝ,(∀ y : ℝ,R x≤R y) ↔
      (a≤b ∧ |x|=L) ∨ (b≤a ∧ |x|=U) := by
  intro L U c R a b; have pp := hp.1; have h := hp.2
  have p1 : 0<1-p := by linarith only [h]
  have p2 : p<1-p := by linarith only [h]
  have pos : 0<L := by
    have t : (2:ℝ)^1<2^n := pow_lt_pow_right₀ (by norm_num) (by omega)
    dsimp only [L]; rw [mul_pow]; nlinarith only [mul_lt_mul_of_pos_right t (pow_pos pp n)]
  let gap := fun k : ℕ => 1-(1-p)^k-(2*p)^k+p^k
  have inc k : gap k≤gap (k+1) := by
    have t := pow_le_pow_left₀ pp.le p2.le k
    have u := pow_le_pow_left₀ pp.le (show p≤2*p by linarith only [pp]) k
    dsimp only [gap]; simp only [pow_succ]; nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr t),
      mul_nonneg (by linarith only [h] : 0≤1-2*p) (sub_nonneg.mpr u)]
  have g0 : 0<gap 2 := by
    dsimp only [gap]; nlinarith only [mul_pos pp (by linarith only [h] : 0<1-2*p)]
  have gu := g0.trans_le ((monotone_nat_of_le_succ inc) (show 2≤n by omega))
  have lu : L<U := by dsimp only [gap] at gu; dsimp only [L,U]; linarith only [gu]
  have pu := pos.trans lu
  let A := c-L^2; let B := c+U-L-U^2
  have rep x : R x=min (A+(|x|-L)^2) (B+(|x|-U)^2) := by
    have sq := sq_abs x; dsimp only [R,A,B]; split_ifs with side
    · have t : 0≤1-2*|x| := by linarith only [side]
      rw [min_eq_left (by nlinarith only [mul_nonneg (sub_pos.mpr lu).le t])]
      nlinarith only [sq]
    · have t : 0≤2*|x|-1 := by linarith only [lt_of_not_ge side]
      rw [min_eq_right (by nlinarith only [mul_nonneg (sub_pos.mpr lu).le t])]
      nlinarith only [sq]
  have floor x : min A B≤R x := by
    rw [rep,le_min_iff]; exact ⟨(min_le_left ..).trans (le_add_of_nonneg_right (sq_nonneg _)),
      (min_le_right ..).trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  have price : B-A=(U-L)*(b-a) := by
    dsimp only [A,B,a,b,L,U]; rw [mul_pow]; ring
  have cmp : A≤B ↔ a≤b := by
    rw [←sub_nonneg,price,mul_nonneg_iff_of_pos_left (sub_pos.mpr lu),sub_nonneg]
  have rev : B≤A ↔ b≤a := by
    rw [←sub_nonpos,price,←mul_zero (U-L),mul_le_mul_iff_right₀ (sub_pos.mpr lu),sub_nonpos]
  refine ⟨pos,lu,?_⟩; intro x
  have opt : (∀ y : ℝ,R x≤R y) ↔ R x=min A B := by
    constructor
    · intro best; apply le_antisymm _ (floor x); apply le_min
      · have l := best L; rw [rep L,abs_of_pos pos,sub_self] at l
        simpa only [zero_pow (by decide : 2≠0),add_zero] using l.trans (min_le_left ..)
      · have l := best U; rw [rep U,abs_of_pos pu,sub_self] at l
        simpa only [zero_pow (by decide : 2≠0),add_zero] using l.trans (min_le_right ..)
    · intro eq y; rw [eq]; exact floor y
  rw [opt]; constructor
  · intro eq; rw [rep] at eq; rcases le_total (A+(|x|-L)^2) (B+(|x|-U)^2) with left|right
    · rw [min_eq_left left] at eq; have e := eq.le.trans (min_le_left ..)
      have z : |x|-L=0 := by nlinarith only [e,sq_nonneg (|x|-L)]
      rw [z] at eq; simp only [zero_pow (by decide : 2≠0),add_zero] at eq
      exact Or.inl ⟨cmp.mp (eq.le.trans (min_le_right ..)),sub_eq_zero.mp z⟩
    · rw [min_eq_right right] at eq; have e := eq.le.trans (min_le_right ..)
      have z : |x|-U=0 := by nlinarith only [e,sq_nonneg (|x|-U)]
      rw [z] at eq; simp only [zero_pow (by decide : 2≠0),add_zero] at eq
      exact Or.inr ⟨rev.mp (eq.le.trans (min_le_left ..)),sub_eq_zero.mp z⟩
  · rintro (⟨le,eq⟩|⟨le,eq⟩) <;> apply le_antisymm _ (floor x)
    · rw [rep,eq,min_eq_left (cmp.mpr le),sub_self]; simp
    · rw [rep,eq,min_eq_right (rev.mpr le),sub_self]; simp

end MathlibExt.Probability
