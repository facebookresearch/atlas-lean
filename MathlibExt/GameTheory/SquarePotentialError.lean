/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # The nearest potential on a square of unilateral moves -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SquarePotentialError

open Finset

/-- **Weighted error on the square of profiles.** Number the four outcomes of a two-by-two
game cyclically, so each forward edge changes just one action. Let $g_i$ be the moving
player's payoff gain and $w_i$ a real weight on that edge. A real-valued potential fits at a
real level $e$ if every forward difference misses its gain by at most $e w_i$; reversing an
edge negates both differences, hence has the same error. The predicate places no sign condition
on the weights or the level; `minimax_error` assumes $w_i>0$, where $w_i$ reads as an allowed
error weight and $e$ as a normalized error.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (4.9), p. 87, requires exact equality
of unilateral differences. The weighted error criterion for a square is defined here. -/
def Fits (g w φ : Fin 4 → ℝ) (e : ℝ) := ∀ i, |g i - (φ (i + 1) - φ i)| ≤ e * w i

private theorem cancel (φ : Fin 4 → ℝ) : ∑ i, (φ (i + 1) - φ i) = 0 := by
  rw [sum_sub_distrib]; have z := Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) φ
  change (∑ i, φ (i + 1))=∑ i, φ i at z; rw [z, sub_self]

/-- **Optimal uniform error for prescribed edge weights.** On a square with real unilateral
gains $g_i$ in cyclic order and positive tolerances $w_i$, let $C$ be the sum of the gains
and $W$ the sum of the weights. The least feasible error level is $|C|/W$. Some minimizing
potential has signed residual $Cw_i/W$ on every edge. In particular an exact potential exists
if and only if the circulation vanishes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (4.9), p. 87, defines exact potential
games. The weighted minimax formula and an attaining potential are proved here. -/
theorem minimax_error (g w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    let C := ∑ i, g i; let W := ∑ i, w i
    IsLeast {e : ℝ | ∃ φ, Fits g w φ e} (|C|/W) ∧
      (∃ φ : Fin 4 → ℝ, ∀ i, g i - (φ (i + 1) - φ i)=C * w i / W) ∧
      ((∃ φ, Fits g w φ 0) ↔ C=0) := by
  intro C W
  have pos : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  let h := fun i => g i - C * w i / W
  have zero : (∑ i, h i)=0 := by
    dsimp [h]; rw [sum_sub_distrib,← sum_div,← mul_sum]
    change C - C * W / W=0; rw [mul_div_cancel_right₀ _ pos.ne', sub_self]
  let φ : Fin 4 → ℝ := ![0, h 0, h 0 + h 1, h 0 + h 1 + h 2]
  have diff (i : Fin 4) : φ (i + 1) - φ i = h i := by
    have z : h 0 + h 1 + h 2 + h 3=0 := by simpa [Fin.sum_univ_succ, add_assoc] using zero
    fin_cases i <;> norm_num [φ, Fin.reduceFinMk]; linarith
  have err (i : Fin 4) : g i - (φ (i + 1) - φ i)=C * w i / W := by rw [diff]; dsimp [h]; ring
  have att : Fits g w φ (|C|/W) := by
    intro i; rw [err, abs_div, abs_mul, abs_of_pos (hw i), abs_of_pos pos]; apply le_of_eq; ring
  have lower (ψ : Fin 4 → ℝ) (e : ℝ) (fit : Fits g w ψ e) : |C|/W ≤ e := by
    have z : (∑ i, (g i - (ψ (i + 1) - ψ i)))=C := by rw [sum_sub_distrib, cancel, sub_zero]
    have le := abs_sum_le_sum_abs (fun i => g i - (ψ (i + 1) - ψ i)) univ
    have k := sum_le_sum (s := univ) (fun i _ => fit i); rw [z] at le; rw [← mul_sum] at k
    exact (div_le_iff₀ pos).2 (le.trans k)
  refine ⟨⟨⟨φ, att⟩, ?_⟩,⟨φ, err⟩, ?_⟩
  · rintro e ⟨ψ, fit⟩; exact lower ψ e fit
  · constructor
    · rintro ⟨ψ, fit⟩; have e := (div_le_iff₀ pos).1 (lower ψ 0 fit); simpa using e
    · intro e; exact ⟨φ, by simpa [e] using att⟩

/-- **Incentive bound at a potential maximum.** If a vertex of the square maximizes a fitting
potential, the forward deviation from that vertex gains at most its edge allowance, and the
backward deviation gains at most the preceding edge's allowance. For unit weights the optimal
uniform bound furnished by a fitted potential is one quarter the absolute circulation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 4.4.3, p. 87, shows that maximizing an exact
potential produces a pure equilibrium. The edgewise approximate guarantee is proved here. -/
theorem at_maximum (g w φ : Fin 4 → ℝ) (e : ℝ) (fit : Fits g w φ e) (i : Fin 4)
    (top : ∀ j, φ j ≤ φ i) : g i ≤ e * w i ∧ -g (i - 1) ≤ e * w (i - 1) := by
  have a := (abs_le.mp (fit i)).2; have b := (abs_le.mp (fit (i - 1))).1
  rw [sub_add_cancel] at b; exact ⟨by linarith [top (i + 1)], by linarith [top (i - 1)]⟩

end MathlibExt.GameTheory.SquarePotentialError
