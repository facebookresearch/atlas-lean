/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Sharp finite clearance for a horizontal contour

## References

* B. Green, *The Prime Number Theorem*, Oxford C3.8, Hilary 2018, §7.4.
-/

namespace Complex

/-- **A horizontal contour separated from finitely many ordinates.**
Let $M$ be a natural number, let $\rho_1,\ldots,\rho_M$ be complex numbers, and fix a real
starting height $U$ and spacing $h>0$. Among the $M+1$ heights $U+jh$ for $0\le j\le M$
there is one whose entire horizontal line is at distance at least $h/2$ from every $\rho_i$.
For $M>0$, an interval of length $L$ therefore gives clearance $L/(2M)$ by taking $h=L/M$.

Source: B. Green, [*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf), Oxford C3.8 (Hilary 2018), §7.4, proof of Lemma 7.2, pp. 45–46. This finite packing bound is derived here. -/
public theorem good_ordinate_grid_clearance (M : ℕ) (ρ : Fin M → ℂ) (U h : ℝ) (hh : 0 < h) :
    ∃ j : Fin (M + 1), ∀ z : ℂ, z.im = U + j.val * h → ∀ i, h / 2 ≤ ‖z - ρ i‖ := by
  have gap : ∃ j : Fin (M+1), ∀ i, h/2 ≤ |U+j.val*h-(ρ i).im| := by
    by_contra! bad
    choose f hf using bad
    have sep {a b : Fin (M+1)} (hab : a < b) : f a ≠ f b := by
      intro e; have ha := (abs_lt.mp (hf a)).1; have hb := (abs_lt.mp (hf b)).2
      rw [e] at ha; have hj : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
      linarith [mul_le_mul_of_nonneg_right hj hh.le]
    have inj : Function.Injective f := fun a b e => le_antisymm
      (le_of_not_gt fun h => sep h e.symm) (le_of_not_gt fun h => sep h e)
    have H := Fintype.card_le_of_injective f inj; simp at H
  obtain ⟨j,hj⟩ := gap; refine ⟨j,?_⟩
  intro z hz i; exact (by simpa only [sub_im,hz] using hj i : h/2 ≤ |(z-ρ i).im|).trans
    (abs_im_le_norm _)

/-- **Sharpness of the finite contour clearance.**
For a positive integer $M$, the $M$ real midpoints $i+1/2$, $0\le i<M$, lie within distance
$1/2$ of every proposed height in $[0,M]$ in the following sense: for each height there is
at least one such midpoint within $1/2$. Rescaling gives the same obstruction for any spacing.

Source: B. Green, [*The Prime Number Theorem*](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf), Oxford C3.8 (Hilary 2018), §7.4, Lemma 7.2, pp. 45–46, for the separated-height argument. The midpoint extremal example is derived here. -/
public theorem midpoint_ordinate_cover (M : ℕ) (hM : 0 < M) (y : ℝ) (hy : y ∈ Set.Icc 0 (M : ℝ)) :
    ∃ i : Fin M, |y - (i.val + (1 / 2 : ℝ))| ≤ 1 / 2 := by
  rcases lt_or_eq_of_le hy.2 with lt | rfl
  · refine ⟨⟨⌊y⌋₊,Nat.floor_lt hy.1 |>.mpr lt⟩,?_⟩
    rw [abs_le]; have h₁ := Nat.floor_le hy.1; have h₂ := Nat.lt_floor_add_one y
    dsimp; constructor <;> linarith
  · refine ⟨⟨M-1,by omega⟩,?_⟩
    have H : ((M-1 : ℕ) : ℝ) = M-1 := by rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    dsimp; rw [H,abs_le]; constructor <;> linarith

end Complex
