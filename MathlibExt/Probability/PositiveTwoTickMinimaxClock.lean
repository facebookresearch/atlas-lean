/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minimax two-tick clocks under positivity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan analyzes symmetric walk matrices by their eigenmodes. The
interval minimax problem for a randomized clock and its positivity transition are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PositiveTwoTickMinimaxClock

/-- **Spectral response of a clock on zero, one and two transitions.** Its masses
are $a,b,c$ in increasing order of delay. A mode multiplied by $x$ per transition
is multiplied by this polynomial on average after the random number of steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan analyzes symmetric walk matrices using eigenvalues. The
two-tick clock response on an interval of possible modes is defined here. -/
def response (a b c x : ℝ) := a+b*x+c*x^2

/-- **The minimax clock loses its idle mass at a sharp spectral endpoint.** The
unknown nonconstant mode lies in $[-1,t]$, with $0\le t<1$. Put $m=(t-1)/2$ and
$h=(1+t)/2$. If $2m^2\ge h^2$ the optimal response alternates at the two ends and
middle. Otherwise the positivity constraint forces zero probability of zero steps.
The displayed error bound is attained at the right end in both regimes, and no
other probability triple even ties that bound throughout the interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan gives a spectral decomposition for symmetric matrices. The
positivity-constrained interval design and its unique optimizer are derived here. -/
theorem minimax (t : ℝ) (domain : 0 ≤ t ∧ t < 1) :
    let m := (t-1)/2; let h := (1+t)/2; let D := 2*(1-m)^2-h^2; let low := 0≤2*m^2-h^2
    let A := if low then (2*m^2-h^2)/D else 0
    let B := if low then -4*m/D else (1-t)/(2-t)
    let C := if low then 2/D else 1/(2-t)
    let R := if low then h^2/D else t/(2-t)
    (0≤A ∧ 0≤B ∧ 0≤C ∧ A+B+C=1) ∧ response A B C t=R ∧
      (∀ x∈Set.Icc (-1:ℝ) t,|response A B C x|≤R) ∧
      ∀ a b c : ℝ,0≤a → 0≤b → 0≤c → a+b+c=1 →
        ((∀ x∈Set.Icc (-1:ℝ) t,|response a b c x|≤R) ↔ a=A ∧ b=B ∧ c=C) := by
  intro m h D low A B C R; obtain ⟨pt,lt⟩ := domain
  have hm : m<0 := by dsimp [m]; linarith
  have ph : 0<h := by dsimp [h]; linarith
  have pD : 0<D := by dsimp [D,m,h]; nlinarith only [lt,pt,sq_nonneg t]
  have den : 0<2-t := by linarith
  have ends : -1=m-h ∧ t=m+h := by dsimp [m,h]; constructor <;> ring
  have actual x : response A B C x=if low then (2*(x-m)^2-h^2)/D else x*(x+1-t)/(2-t) := by
    dsimp only [response,A,B,C]; split <;> field_simp <;> ring
  have unit : A+B+C=1 := by
    have v := actual 1; simp only [response,one_pow,mul_one] at v
    rw [v]; split
    · exact div_self pD.ne'
    · field_simp; ring
  have r t' (eq : t'=m-h ∨ t'=t) : response A B C t'=R := by
    rw [actual]; dsimp only [R]; split
    · rcases eq with rfl|rfl
      · ring
      · rw [ends.2]; ring
    · rcases eq with rfl|rfl
      · rw [←ends.1]; ring
      · ring
  have bound x (hx : x∈Set.Icc (-1:ℝ) t) : |response A B C x|≤R := by
    obtain ⟨l,u⟩ := hx; rw [actual]; dsimp only [R]; split <;> rw [abs_le]
    · have v := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u); rw [ends.1,ends.2] at v
      constructor
      · rw [←neg_div,div_le_div_iff_of_pos_right pD]; nlinarith only [sq_nonneg (x-m)]
      · rw [div_le_div_iff_of_pos_right pD]; nlinarith only [v,ends.2]
    · rename_i high; change ¬0≤2*m^2-h^2 at high; dsimp [m,h] at high
      constructor
      · rw [←neg_div,div_le_div_iff_of_pos_right den]; nlinarith only [high,sq_nonneg (2*x+1-t)]
      · rw [div_le_div_iff_of_pos_right den]
        nlinarith only [mul_nonneg (sub_nonneg.mpr u) (by linarith : 0≤x+1)]
  refine ⟨⟨?_,?_,?_,unit⟩,r _ (.inr rfl),bound,?_⟩
  · dsimp [A]; split <;> first | exact div_nonneg (by assumption) pD.le | rfl
  · dsimp [B]; split <;> apply div_nonneg <;> linarith
  · dsimp [C]; split <;> positivity
  · intro a b c pa _ _ sum; constructor
    · intro fit; let U := a-A; let V := C-c
      have delta x : response a b c x-response A B C x=(1-x)*(U+V*x) := by
        dsimp [response,U,V]; linear_combination x*(sum-unit)
      have endLe x (hx : x∈Set.Icc (-1:ℝ) t) (sat : response A B C x=R) : U+V*x≤0 := by
        have q := (abs_le.mp (fit x hx)).2; have e := delta x; rw [sat] at e
        exact nonpos_of_mul_nonpos_right (show (1-x)*(U+V*x)≤0 by linarith) (by linarith [hx.2])
      have a1 := endLe (-1) ⟨le_rfl,by linarith⟩ (r _ (.inl ends.1))
      have a2 := endLe t ⟨by linarith,le_rfl⟩ (r _ (.inr rfl))
      have both : U=0 ∧ V=0 := by
        by_cases q : low
        · have mid : response A B C m= -R := by
            rw [actual,ite_eq_left q]; dsimp only [R]; rw [ite_eq_left q]; ring
          have lo := (abs_le.mp (fit m ⟨by linarith [ends.1],by linarith [ends.2]⟩)).1
          have e := delta m; rw [mid] at e
          have mm := nonneg_of_mul_nonneg_right (show 0≤(1-m)*(U+V*m) by linarith)
            (by linarith : 0<1-m)
          rw [ends.1] at a1; rw [ends.2] at a2; have z : V*h=0 := by nlinarith only [mm,a1,a2]
          have v0 := (mul_eq_zero.mp z).resolve_right ph.ne'
          exact ⟨le_antisymm (by simpa [v0] using a2) (by simpa [v0] using mm),v0⟩
        · have u0 : 0≤U := by dsimp only [U,A]; rw [ite_eq_right q,sub_zero]; exact pa
          have p : 0<t := by
            by_contra! l; have eq : t=0 := le_antisymm l pt; apply q; norm_num [low,m,h,eq]
          have v0 : V=0 := by
            have vp : 0≤V := by linarith only [a1,u0]
            by_contra ne; have pp := mul_pos (lt_of_le_of_ne vp (Ne.symm ne)) p
            linarith only [pp,u0,a2]
          exact ⟨le_antisymm (by simpa [v0] using a2) u0,v0⟩
      dsimp only [U,V] at both; obtain ⟨i,j⟩ := both; exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact bound

end MathlibExt.Probability.PositiveTwoTickMinimaxClock
