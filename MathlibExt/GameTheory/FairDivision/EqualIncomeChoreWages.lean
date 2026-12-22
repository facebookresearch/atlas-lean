/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Three competitive wage systems for the same two divisible chores -/

@[expose] public section
namespace MathlibExt.GameTheory.EqualIncomeChoreWages

/-- **Clearing wage and work shares when both workers must earn one.** The two tasks
have one unit each. The first worker's unit costs are $a,b$ and the second's are $b,a$.
With positive wages $x,y$, let $u,v$ be the first worker's shares. Each worker chooses
only tasks with minimum cost per unit of earnings, with ties permitting a split. Both
must earn one; the second receives all remaining work. The four cross-multiplied
comparisons express optimal task choice for divisible work at the offered wages.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, defines demand
at posted prices. The chore market and its earnings constraints are defined here. -/
def clears (a b x y u v : ℝ) :=
  0<x ∧ 0<y ∧ u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧ x * u + y * v=1 ∧ x * (1 - u) + y * (1 - v)=1 ∧
  (0<u → a * y≤b * x) ∧ (0<v → b * x≤a * y) ∧ (u<1 → b * y≤a * x) ∧ (v<1 → a * x≤b * y)

/-- **Three isolated wage systems clear, including two with costly assignments.** If
$0<a<b$, put $l=2a/(a+b)$, $h=2b/(a+b)$, and $t=(b-a)/(2b)$. The only wage pairs
are $(l,h),(1,1),(h,l)$; the first worker receives respectively $(1,t),(1,0),(1-t,0)$.
The equal-wage allocation uniquely minimizes total physical disutility. The two other
equilibria have the same strictly larger total cost, exceeding the minimum by
$(b-a)^2/(2b)$. The excess cost is not a difference in income: both workers earn one
in each equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, describes choices
at prices. The isolated chore wages and welfare gap are proved here. -/
theorem three (a b : ℝ) (pos : 0 < a) (order : a < b) :
    let l := 2 * a / (a + b); let h := 2 * b / (a + b); let t := (b - a) / (2 * b)
    let cost := fun u v : ℝ => a * u + b * v + b * (1 - u) + a * (1 - v)
    (∀ x y u v, clears a b x y u v ↔ (x=l ∧ y=h ∧ u=1 ∧ v=t) ∨
      (x=1 ∧ y=1 ∧ u=1 ∧ v=0) ∨ (x=h ∧ y=l ∧ u=1 - t ∧ v=0)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,∀ v ∈ Set.Icc (0 : ℝ) 1,
        2 * a ≤ cost u v ∧ (cost u v=2 * a ↔ u=1 ∧ v=0)) ∧
      cost 1 t=2 * a + (b - a) ^ 2 / (2 * b) ∧ cost (1 - t) 0=cost 1 t ∧ 2 * a<cost 1 t := by
  intro l h t cost
  have bp := pos.trans order; have ab := add_pos pos bp; have two : 0<2 * b := by linarith
  have lp : 0<l := div_pos (by linarith) ab; have hp : 0<h := div_pos (by linarith) ab
  have tp : 0<t := div_pos (sub_pos.mpr order) two
  have tu : t<1 := (div_lt_one two).2 (by linarith)
  have sum : l + h=2 := by dsimp [l, h]; field_simp
  have tie : a * h=b * l := by dsimp [l, h]; ring
  have above : a * l<b * h := by
    dsimp [l, h]; field_simp; nlinarith only [mul_pos (sub_pos.mpr order) ab]
  have budget : l + h * t=1 := by dsimp [l, h, t]; field_simp; ring
  have lhs : l * (a + b)=2 * a := div_mul_cancel₀ _ ab.ne'
  have rhs : h * (a + b)=2 * b := div_mul_cancel₀ _ ab.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y u v; constructor
    · rintro ⟨xp, yp, hu, hv, B, C, A1, A2, B1, B2⟩
      have total : x + y=2 := by linarith only [B, C]
      rcases eq_or_lt_of_le hv.1 with z|vp
      · have zero := z.symm; subst v; simp only [mul_zero, add_zero] at B
        rcases lt_or_eq_of_le hu.2 with us|full
        · right; right
          have yy := B1 us; have xx := B2 (by norm_num)
          have ex : x=h := by
            apply mul_right_cancel₀ ab.ne'
            nlinarith only [xx, yy, total, rhs, congrArg (b*·) total]
          subst x; have ey : y=l := by linarith only [sum, total]
          refine ⟨rfl, ey, ?_, rfl⟩; apply mul_left_cancel₀ hp.ne'; linarith only [budget, sum, B]
        · subst u; right; left; simp_all
      · have e := A2 vp
        have full : u=1 := by
          by_contra ne; have q := B1 (lt_of_le_of_ne hu.2 ne)
          nlinarith only [e, q, mul_pos (sub_pos.mpr order) (add_pos xp yp)]
        subst u; have ne := A1 zero_lt_one
        have ex : x=l := by
          apply mul_right_cancel₀ ab.ne'
          nlinarith only [e, ne, lhs, congrArg (a*·) total]
        subst x; have ey : y=h := by linarith only [sum, total]
        subst y; refine Or.inl ⟨rfl, rfl, rfl, ?_⟩; apply mul_left_cancel₀ hp.ne'
        linarith only [B, budget]
    · rintro (⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩) <;>
        dsimp [clears] <;> grind
  · intro u hu v hv; have X := mul_nonneg (sub_nonneg.mpr order.le) (sub_nonneg.mpr hu.2)
    have Y := mul_nonneg (sub_nonneg.mpr order.le) hv.1
    refine ⟨by dsimp [cost]; nlinarith only [X, Y], ?_, ?_⟩
    · intro e; dsimp [cost] at e; constructor
      · by_contra ne
        nlinarith only [e, Y, mul_pos (sub_pos.mpr order) (sub_pos.mpr (lt_of_le_of_ne hu.2 ne))]
      · by_contra ne
        nlinarith only [e, X, mul_pos (sub_pos.mpr order) (lt_of_le_of_ne hv.1 (Ne.symm ne))]
    · rintro ⟨rfl, rfl⟩; dsimp [cost]; ring
  · dsimp [cost, t]; field_simp; ring
  · dsimp [cost]; ring
  · dsimp [cost]; nlinarith only [mul_pos (sub_pos.mpr order) tp]

end MathlibExt.GameTheory.EqualIncomeChoreWages
