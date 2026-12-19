/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Championship probabilities in a three-team round robin -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RoundRobinTitleGap

/-- **Title chance of the first of three teams in a single round robin.** With positive
strengths $a,b,c$, each pair plays once, independently. The first team in a match
wins with probability its strength divided by the sum of both strengths. Two wins
secure the championship. If each team wins once, draw uniformly among all three.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The match rule and the title lottery are specific to this tournament. -/
def title (a b c : ℝ) := a / (a + b) * (a / (a + c))+
  (a / (a + b) * (b / (b + c)) * (c / (c + a)) + b / (b + a) * (c / (b + c)) * (a / (a + c))) / 3

/-- **Equal chasing strengths maximize a favorite's round-robin advantage.**
Normalize the three positive strengths to sum to one. Every difference between title
chances is the corresponding strength difference multiplied by the same factor, above
one and at most $9/8$. The upper bound is attained by the factor only at equal
strengths. Above-average teams beat their strength shares, and below-average teams
fall short. Fix a team of strength $a>1/3$ and hold the total strength of its two
rivals fixed. Its title chance is uniquely maximized when those rivals are equal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the independent
randomization convention. The amplification and opponent comparison are derived here. -/
theorem amplification (a b c : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (unit : a + b + c = 1) :
    let D := (a + b) * (a + c) * (b + c); let k := 1 + a * b * c / D
    1<k ∧ k≤9 / 8 ∧ (k=9 / 8 ↔ a=b ∧ b=c) ∧
      title a b c - title b a c=k * (a - b) ∧
      (a<title a b c ↔ 1 / 3<a) ∧ (title a b c<a ↔ a<1 / 3) ∧
      (1 / 3<a → ∀ u v, 0<u → 0<v → u + v=b + c →
        title a u v≤title a ((b + c) / 2) ((b + c) / 2) ∧
          (title a u v=title a ((b + c) / 2) ((b + c) / 2) ↔ u=v)) := by
  intro D k
  have dp : 0<D := by dsimp [D]; positivity
  have size : D - 8 * a * b * c=a * (b - c) ^ 2 + b * (a - c) ^ 2 + c * (a - b) ^ 2 := by
    dsimp [D]; ring
  have identity x y z (xp : 0<x) (yp : 0<y) (zp : 0<z) (mass : x + y + z=1) :
      title x y z=x + (x - 1 / 3) * (x * y * z / ((x + y) * (x + z) * (y + z))) := by
    dsimp [title]; rw [add_comm z x, add_comm y x]; field_simp
    rw [show z=1 - x - y by linarith only [mass]]; ring
  have form : title a b c=a + (a - 1 / 3) * (a * b * c / D) := identity a b c pa pb pc unit
  have bp : 0<a * b * c / D := div_pos (by positivity) dp
  have bound : 8 * a * b * c≤D := by
    nlinarith only [size, mul_nonneg pa.le (sq_nonneg (b - c)),
      mul_nonneg pb.le (sq_nonneg (a - c)),
      mul_nonneg pc.le (sq_nonneg (a - b))]
  refine ⟨by dsimp [k]; linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [k]; have h : a * b * c / D≤1 / 8 := (div_le_iff₀ dp).2 (by linarith); linarith
  · constructor
    · intro eq; have z : 8 * a * b * c=D := by
        have frac : a * b * c / D=1 / 8 := by dsimp [k] at eq; linarith
        have z := (div_eq_iff dp.ne').1 frac; linarith
      constructor
      · by_contra ne; nlinarith only [z, size, mul_pos pc (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
          mul_nonneg pa.le (sq_nonneg (b - c)),
      mul_nonneg pb.le (sq_nonneg (a - c))]
      · by_contra ne; nlinarith only [z, size, mul_pos pa (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
          mul_nonneg pc.le (sq_nonneg (a - b)), mul_nonneg pb.le (sq_nonneg (a - c))]
    · rintro ⟨e, f⟩; have z : D=8 * a * b * c := by rw [e, f] at size ⊢; nlinarith only [size]
      dsimp only [k]; rw [z]; field_simp; ring
  · have other := identity b a c pb pa pc (by linarith)
    have dr : (b + a) * (b + c) * (a + c)=D := by dsimp [D]; ring
    rw [dr, show b * a * c=a * b * c by ring] at other; rw [other, form]; dsimp [k]; ring
  · rw [form]; constructor
    · intro h; by_contra! bad
      nlinarith only [h, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) bp.le]
    · intro h; linarith only [mul_pos (sub_pos.mpr h) bp]
  · rw [form]; constructor
    · intro h; by_contra! bad; nlinarith only [h, mul_nonneg (sub_nonneg.mpr bad) bp.le]
    · intro h; linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr h) bp]
  · intro above u v pu pv sum; let m := (b + c) / 2
    have pm : 0<m := by dsimp [m]; positivity
    have cmp x y (px : 0<x) (py : 0<y) (s : x + y=b + c) :
        title a x y=a + (a - 1 / 3) * (a / (b + c)) * (x * y / (a + x * y)) := by
      have h := identity a x y pa px py (by linarith)
      have eq : (a + x) * (a + y)=a + x * y := by
        nlinarith only [congrArg (a*·) unit, congrArg (a*·) s]
      rw [h, eq, s]; field_simp
    have ms : m + m=b + c := by dsimp [m]; ring
    rw [cmp _ _ pu pv sum, cmp _ _ pm pm ms]
    have factor : 0<(a - 1 / 3) * (a / (b + c)) := mul_pos (sub_pos.mpr above) (by positivity)
    have den : 0<a + u * v := by positivity
    have den' : 0<a + m * m := by positivity
    have diff : 4 * (m * m - u * v)=(u - v) ^ 2 := by dsimp [m]; rw [← sum]; ring
    constructor
    · apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ factor.le
      apply (div_le_div_iff₀ den den').2
      nlinarith only [mul_nonneg pa.le (show 0≤m * m - u * v by
        nlinarith only [diff, sq_nonneg (u - v)])]
    · constructor
      · intro h; have eq := (div_eq_div_iff den.ne' den'.ne').1
          (mul_left_cancel₀ factor.ne' (add_left_cancel h))
        by_contra ne; nlinarith only [eq, congrArg (a*·) diff,
          mul_pos pa (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · intro e; have f : u=m := by linarith only [ms, sum, e]
        rw [← e, f]

end MathlibExt.GameTheory.RoundRobinTitleGap
