/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Two-source oracle menus with a cloned address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates oracle averages. The cloned
conditional address menu and hidden source are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClonedAddressTwoSourceOdds

/-- **Doubled winning share for the single address against clones of its rival.**
The hidden source is chosen fairly before a menu is presented. Relative to the
single address, the two sources give a competing address odds $x,y$. With $k$
identical copies of that competitor, each source gives it $k$ times its original
mass. Doubling the average winning share removes the fair mixing factor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an oracle average. Conditional
sampling from a fair mixture of cloned menus is defined here. -/
noncomputable def share (x y k : ℝ) := 1/(1+k*x)+1/(1+k*y)

private theorem menu (x y X Y : ℝ) (px : 0 < x) (py : 0 < y) (pX : 0 < X) (pY : 0 < Y)
    (obs : ∀ k ∈ [(1 : ℝ), 2, 3], share x y k = share X Y k) :
    (x=X ∧ y=Y) ∨ (x=Y ∧ y=X) := by
  let a := x+y; let A := X+Y; let b := x*y; let B := X*Y
  have line k (hk : k∈[(1:ℝ),2,3]) (pos : 0<k) :
      (A-a)+2*k*(B-b)+k^2*(a*B-A*b)=0 := by
    have e := obs k hk; dsimp [share] at e
    have live (z : ℝ) (p : 0<z) : 1+k*z≠0 := by positivity
    field_simp [live _ px,live _ py,live _ pX,live _ pY] at e
    dsimp only [a,b,A,B]; apply mul_left_cancel₀ pos.ne'; linear_combination e
  have l := line 1 (by simp) (by norm_num); have m := line 2 (by simp) (by norm_num)
  have r := line 3 (by simp) (by norm_num)
  have sums : a=A := by linear_combination -3*l+3*m-r
  have prods : b=B := by linear_combination (5*l-8*m+3*r)/4
  dsimp only [a,A] at sums; dsimp only [b,B] at prods
  have z : (x-X)*(x-Y)=0 := by linear_combination x*sums-prods
  rcases mul_eq_zero.mp z with z|z
  · left; constructor <;> linarith only [sums,z]
  · right; constructor <;> linarith only [sums,z]

/-- **Three cloned menus synchronize two hidden odds profiles over all labels.**
The four candidate profiles are strictly positive and each is in units where
its own reference label has weight one. No source is observed. At every ordered
pair compare its winner shares at clone counts one, two and three. Equality is
equivalent to equality of the two whole profiles, possibly exchanging sources
once for all labels. This includes coincident odds and identical sources.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates means of oracle values. Global
recovery of the anonymous odds profiles from these three cloned menus is proved here. -/
theorem identify {I : Type*} (o : I) (p q P Q : I → ℝ)
    (pos : ∀ i, 0 < p i ∧ 0 < q i ∧ 0 < P i ∧ 0 < Q i)
    (units : p o = 1 ∧ q o = 1 ∧ P o = 1 ∧ Q o = 1) :
    (∀ i j,∀ k∈[(1:ℝ),2,3],share (p i/p j) (q i/q j) k=share (P i/P j) (Q i/Q j) k) ↔
      (p=P ∧ q=Q) ∨ (p=Q ∧ q=P) := by
  constructor
  · intro obs
    have hit i j := menu _ _ _ _ (div_pos (pos i).1 (pos j).1)
      (div_pos (pos i).2.1 (pos j).2.1) (div_pos (pos i).2.2.1 (pos j).2.2.1)
      (div_pos (pos i).2.2.2 (pos j).2.2.2) (obs i j)
    have sites i : (p i=P i ∧ q i=Q i) ∨ (p i=Q i ∧ q i=P i) := by
      simpa only [units.1,units.2.1,units.2.2.1,units.2.2.2,div_one] using hit i o
    have clash i j (a : p i≠q i) (h : p i=P i ∧ q i=Q i) (k : p j=Q j ∧ q j=P j) : p j=q j := by
      have e := hit i j; rw [←h.1,←h.2,←k.1,←k.2] at e
      rcases e with l|r
      · have z := l.1; field_simp [(pos j).1.ne',(pos j).2.1.ne'] at z
        apply mul_left_cancel₀ (pos i).1.ne'; linear_combination -z
      · have z := r.1; field_simp [(pos j).1.ne'] at z; contradiction
    by_cases straight : ∀ i,p i=P i ∧ q i=Q i
    · exact Or.inl ⟨funext fun i ↦ (straight i).1,funext fun i ↦ (straight i).2⟩
    push Not at straight; obtain ⟨j,bad⟩ := straight
    have swap := (sites j).resolve_left (by tauto)
    have neq : p j≠q j := by intro eq; apply bad <;> grind
    have all i : p i=Q i ∧ q i=P i := by
      rcases sites i with a|a
      · have b : p i=q i := by by_contra ne; exact neq (clash i j ne a swap)
        grind
      · exact a
    exact Or.inr ⟨funext fun i ↦ (all i).1,funext fun i ↦ (all i).2⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) i j k _ <;> simp [share,add_comm]

end MathlibExt.Probability.ClonedAddressTwoSourceOdds
