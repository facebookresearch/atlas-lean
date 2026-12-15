/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.ZMod.Defs

/-!
# The discrete gradient estimate at a maximizing index

Draft. The algebraic core of the gradient bound (CMMT, proof of Proposition 3.7). For the
mutation sums `S j = ∑_ℓ w ℓ p (j + ℓ) e^{c (β (j + ℓ) - β j)}` and an index `i` maximizing
`g j = (A (j + s) - A j) / δ + λ A (j + s)` with `λ = L_p / p_min` and `|β - A| ≤ θ`,
`(S (i + s) - S i) / δ + λ S (i + s)` is at most `λ p̄ e ∑ w` plus terms carrying `θ`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

namespace GradEstimate

theorem exp_mul_two_sub_le (X : ℝ) : Real.exp X * (2 - X) ≤ Real.exp 1 := by
  -- `e^X (2 - X) ≤ e^{X} e^{1 - X} = e` since `2 - X ≤ e^{1 - X}`.
  have h := Real.add_one_le_exp (1 - X)
  calc Real.exp X * (2 - X) ≤ Real.exp X * Real.exp (1 - X) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp 1 := by rw [← Real.exp_add]; ring_nf

theorem exp_sub_exp_le (X Y : ℝ) : Real.exp X - Real.exp Y ≤ Real.exp X * (X - Y) := by
  have h := Real.add_one_le_exp (Y - X)
  have : Real.exp X * (Y - X + 1) ≤ Real.exp X * Real.exp (Y - X) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  rw [← Real.exp_add, add_sub_cancel] at this
  nlinarith

variable {m : ℕ} [NeZero m]

/-- **The gradient estimate at a maximizing index.** -/
theorem slope_le (w p β A : Fin m → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) {pmin pbar Lp c δ θ : ℝ}
    (hpmin : 0 < pmin) (hp : ∀ j, pmin ≤ p j ∧ p j ≤ pbar) (hLp : 0 ≤ Lp) (s : Fin m)
    (hps : ∀ j, p (j + s) ≤ p j + Lp * δ) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hθ : ∀ j, |β j - A j| ≤ θ) (i : Fin m)
    (hmax : ∀ j, (A (j + s) - A j) / δ + Lp / pmin * A (j + s) ≤
      (A (i + s) - A i) / δ + Lp / pmin * A (i + s)) :
    ((∑ ℓ, w ℓ * p (i + s + ℓ) * Real.exp (c * (β (i + s + ℓ) - β (i + s)))) -
        ∑ ℓ, w ℓ * p (i + ℓ) * Real.exp (c * (β (i + ℓ) - β i))) / δ +
      Lp / pmin * ∑ ℓ, w ℓ * p (i + s + ℓ) * Real.exp (c * (β (i + s + ℓ) - β (i + s))) ≤
    Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, w ℓ +
      (Lp / pmin * Lp * δ + pbar * (2 * c * (Lp / pmin) * θ + 4 * c * θ / δ)) *
        ∑ ℓ, w ℓ * Real.exp (c * (β (i + s + ℓ) - β (i + s))) := by
  set lam := Lp / pmin with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hLp hpmin.le
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (hθ i)
  have hpbar : 0 ≤ pbar := hpmin.le.trans ((hp i).1.trans (hp i).2)
  -- The termwise bound.
  have hterm : ∀ ℓ, (w ℓ * p (i + s + ℓ) * Real.exp (c * (β (i + s + ℓ) - β (i + s))) -
        w ℓ * p (i + ℓ) * Real.exp (c * (β (i + ℓ) - β i))) / δ +
        lam * (w ℓ * p (i + s + ℓ) * Real.exp (c * (β (i + s + ℓ) - β (i + s)))) ≤
      lam * pbar * Real.exp 1 * w ℓ + (lam * Lp * δ + pbar * (2 * c * lam * θ + 4 * c * θ / δ)) *
        (w ℓ * Real.exp (c * (β (i + s + ℓ) - β (i + s)))) := by
    intro ℓ
    set X := c * (β (i + s + ℓ) - β (i + s))
    set Y := c * (β (i + ℓ) - β i)
    have hcomm : i + s + ℓ = i + ℓ + s := by abel
    -- The maximality of `g` at `i`, at the index `i + ℓ`.
    have hm := hmax (i + ℓ)
    rw [← hcomm] at hm
    have hb1 := abs_le.1 (hθ (i + s + ℓ))
    have hb2 := abs_le.1 (hθ (i + s))
    have hb3 := abs_le.1 (hθ (i + ℓ))
    have hb4 := abs_le.1 (hθ i)
    -- `X - Y ≤ -λ δ X + 2 c δ λ θ + 4 c θ`.
    have hXY : X - Y ≤ -(lam * δ * X) + 2 * c * δ * lam * θ + 4 * c * θ := by
      have h1 : (A (i + s + ℓ) - A (i + ℓ)) - (A (i + s) - A i) ≤
          -(lam * δ * (A (i + s + ℓ) - A (i + s))) := by
        have := hm
        rw [div_add' _ _ _ hδ.ne', div_add' _ _ _ hδ.ne', div_le_div_iff_of_pos_right hδ] at this
        nlinarith
      have h2 : (β (i + s + ℓ) - β (i + ℓ)) - (β (i + s) - β i) ≤
          -(lam * δ * (β (i + s + ℓ) - β (i + s))) + 2 * lam * δ * θ + 4 * θ := by
        nlinarith [mul_le_mul_of_nonneg_left hb1.1 (mul_nonneg hlam0 hδ.le),
          mul_le_mul_of_nonneg_left hb1.2 (mul_nonneg hlam0 hδ.le),
          mul_le_mul_of_nonneg_left hb2.1 (mul_nonneg hlam0 hδ.le),
          mul_le_mul_of_nonneg_left hb2.2 (mul_nonneg hlam0 hδ.le)]
      have : X - Y = c * ((β (i + s + ℓ) - β (i + ℓ)) - (β (i + s) - β i)) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h2 hc
      nlinarith
    have hpl := hp (i + ℓ)
    have hps' : p (i + s + ℓ) ≤ p (i + ℓ) + Lp * δ := by rw [hcomm]; exact hps (i + ℓ)
    have heX := Real.exp_pos X
    have hdiff := exp_sub_exp_le X Y
    have h2X := exp_mul_two_sub_le X
    -- Assemble.
    have key : (p (i + s + ℓ) * Real.exp X - p (i + ℓ) * Real.exp Y) / δ +
        lam * (p (i + s + ℓ) * Real.exp X) ≤
        lam * pbar * Real.exp 1 + (lam * Lp * δ + pbar * (2 * c * lam * θ + 4 * c * θ / δ)) *
          Real.exp X := by
      have e1 : p (i + s + ℓ) * Real.exp X - p (i + ℓ) * Real.exp Y ≤
          Lp * δ * Real.exp X + p (i + ℓ) * (Real.exp X * (X - Y)) := by
        have f1 : p (i + s + ℓ) * Real.exp X ≤ (p (i + ℓ) + Lp * δ) * Real.exp X :=
          mul_le_mul_of_nonneg_right hps' heX.le
        have f2 : p (i + ℓ) * (Real.exp X - Real.exp Y) ≤ p (i + ℓ) * (Real.exp X * (X - Y)) :=
          mul_le_mul_of_nonneg_left hdiff (hpmin.le.trans hpl.1)
        linear_combination f1 + f2
      have e2 : p (i + ℓ) * (Real.exp X * (X - Y)) ≤ p (i + ℓ) * (Real.exp X *
          (-(lam * δ * X) + 2 * c * δ * lam * θ + 4 * c * θ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXY heX.le)
          (hpmin.le.trans hpl.1)
      have e3 : (p (i + s + ℓ) * Real.exp X - p (i + ℓ) * Real.exp Y) / δ ≤
          Lp * Real.exp X + p (i + ℓ) * Real.exp X *
            (-(lam * X) + 2 * c * lam * θ + 4 * c * θ / δ) := by
        rw [div_le_iff₀ hδ]
        have : (Lp * Real.exp X + p (i + ℓ) * Real.exp X *
            (-(lam * X) + 2 * c * lam * θ + 4 * c * θ / δ)) * δ =
            Lp * δ * Real.exp X + p (i + ℓ) * (Real.exp X *
              (-(lam * δ * X) + 2 * c * δ * lam * θ + 4 * c * θ)) := by
          field_simp
        rw [this]; linarith
      have hLpe : Lp * Real.exp X ≤ lam * p (i + ℓ) * Real.exp X := by
        have : Lp ≤ lam * p (i + ℓ) := by
          rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hpmin]
          exact mul_le_mul_of_nonneg_left hpl.1 hLp
        exact mul_le_mul_of_nonneg_right this heX.le
      have e4 : lam * (p (i + s + ℓ) * Real.exp X) ≤
          lam * (p (i + ℓ) * Real.exp X) + lam * Lp * δ * Real.exp X := by
        calc lam * (p (i + s + ℓ) * Real.exp X) ≤ lam * ((p (i + ℓ) + Lp * δ) * Real.exp X) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hps' heX.le) hlam0
          _ = _ := by ring
      have e5 : lam * p (i + ℓ) * (Real.exp X * (2 - X)) ≤ lam * pbar * Real.exp 1 :=
        calc lam * p (i + ℓ) * (Real.exp X * (2 - X)) ≤ lam * p (i + ℓ) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left h2X (mul_nonneg hlam0 (hpmin.le.trans hpl.1))
          _ ≤ lam * pbar * Real.exp 1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpl.2 hlam0) (Real.exp_pos 1).le
      have hq0 : 0 ≤ 2 * c * lam * θ + 4 * c * θ / δ := by positivity
      have e6 : p (i + ℓ) * Real.exp X * (2 * c * lam * θ + 4 * c * θ / δ) ≤
          pbar * Real.exp X * (2 * c * lam * θ + 4 * c * θ / δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpl.2 heX.le) hq0
      linear_combination e3 + hLpe + e4 + e5 + e6
    have hw0 := hw ℓ
    calc (w ℓ * p (i + s + ℓ) * Real.exp X - w ℓ * p (i + ℓ) * Real.exp Y) / δ +
          lam * (w ℓ * p (i + s + ℓ) * Real.exp X)
        = w ℓ * ((p (i + s + ℓ) * Real.exp X - p (i + ℓ) * Real.exp Y) / δ +
          lam * (p (i + s + ℓ) * Real.exp X)) := by ring
      _ ≤ w ℓ * (lam * pbar * Real.exp 1 + (lam * Lp * δ + pbar * (2 * c * lam * θ +
          4 * c * θ / δ)) * Real.exp X) := mul_le_mul_of_nonneg_left key hw0
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hterm ℓ
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact hsum

end GradEstimate

end WantedExt.Biology.HamiltonJacobiLimitWanted
