/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Roots of a real cubic from its signs at two points

For a real cubic `P(x) = a x³ + b x² + c x + d` with `a < 0`:

* if `d = P(0) < 0`, then `P` has at most two positive roots: two distinct positive roots leave
  only a negative third root (`eq_or_eq_of_two_pos_roots`);
* if `P(0) > 0 > P(γ)` for some `γ > 0`, then the roots of `P` in `(0, γ)`, counted with
  multiplicity, number one or three (`card_roots_filter_eq_one_or_three`).

## Implementation notes

Both statements factor `P` over its roots: over two roots `r₁ ≠ r₂` it is
`(x - r₁) (x - r₂) (a x + a (r₁ + r₂) + b)`, and over a root `r₁` it is `x - r₁` times a quadratic.
The signs of the other roots then follow from `P(0) = -a r₁ r₂ r₃` and
`P(γ) = a (γ - r₁) (γ - r₂) (γ - r₃)`.
-/

@[expose] public section

open Polynomial Set

namespace MathlibExt.Algebra.Polynomial.CubicRootsInInterval

/-- **At most two positive roots of a cubic with `a < 0` and `P(0) < 0`.** Let `a < 0` and
`d < 0`, and let `r₁ ≠ r₂` be positive roots of `a x³ + b x² + c x + d`. Every positive root of this
cubic is `r₁` or `r₂`. This is a special case of Descartes' rule of signs
(`Polynomial.roots_countP_pos_le_signVariations`): the coefficients `a, b, c, d`, with `a, d < 0`,
change sign at most twice.

Source: derived here. -/
theorem eq_or_eq_of_two_pos_roots {a b c d r₁ r₂ x : ℝ} (ha : a < 0) (hd : d < 0)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (h₁ : a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0)
    (h₂ : a * r₂ ^ 3 + b * r₂ ^ 2 + c * r₂ + d = 0)
    (hx : 0 < x) (h : a * x ^ 3 + b * x ^ 2 + c * x + d = 0) : x = r₁ ∨ x = r₂ := by
  have hq : a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c) = 0 := by
    have : (r₂ - r₁) * (a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c)) = 0 := by
      linear_combination h₂ - h₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)
  have hf : ∀ y, a * y ^ 3 + b * y ^ 2 + c * y + d =
      (y - r₁) * (y - r₂) * (a * y + a * (r₁ + r₂) + b) :=
    fun y => by linear_combination h₁ + (y - r₁) * hq
  have hL0 : a * (r₁ + r₂) + b < 0 := by
    have h0 := hf 0
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (mul_pos hr₁ hr₂).le hcon]
  by_contra hcon
  push Not at hcon
  have hx' := hf x
  rw [h] at hx'
  have hlin : a * x + a * (r₁ + r₂) + b = 0 := by
    rcases mul_eq_zero.1 hx'.symm with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd (sub_eq_zero.1 h'') hcon.1
      · exact absurd (sub_eq_zero.1 h'') hcon.2
    · exact h'
  nlinarith [mul_neg_of_neg_of_pos ha hx]

/-- **One or three roots in an interval.** Let `a < 0`, `γ > 0` and `d > 0`, and let
`a γ³ + b γ² + c γ + d < 0`. The roots of `a X³ + b X² + c X + d` in `(0, γ)`, counted with
multiplicity, number one or three.

Source: derived here. -/
theorem card_roots_filter_eq_one_or_three {a b c d γ : ℝ} (ha : a < 0) (hγ : 0 < γ)
    (hd : 0 < d) (hPγ : a * γ ^ 3 + b * γ ^ 2 + c * γ + d < 0) :
    ((C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots.filter (fun x => 0 < x ∧ x < γ)).card =
        1 ∨
      ((C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).roots.filter (fun x => 0 < x ∧ x < γ)).card =
        3 := by
  set P : ℝ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d with hP
  have hev : ∀ x, P.eval x = a * x ^ 3 + b * x ^ 2 + c * x + d := fun x => by simp [hP]
  obtain ⟨r₁, ⟨hr₁0, hr₁γ⟩, hr₁'⟩ : ∃ r₁ ∈ Ioo 0 γ, P.eval r₁ = 0 :=
    intermediate_value_Ioo' hγ.le P.continuous.continuousOn
      ⟨by rw [hev]; exact hPγ, by rw [hev]; simpa using hd⟩
  have hr₁ := hr₁'
  rw [hev] at hr₁
  have hmem₁ : 0 < r₁ ∧ r₁ < γ := ⟨hr₁0, hr₁γ⟩
  by_cases hQ : ∃ r₂, a * r₂ ^ 2 + (a * r₁ + b) * r₂ + (a * r₁ ^ 2 + b * r₁ + c) = 0
  · obtain ⟨r₂, hr₂⟩ := hQ
    set r₃ := -(r₁ + r₂) - b / a with hr₃
    have hfac : ∀ x, a * x ^ 3 + b * x ^ 2 + c * x + d = a * (x - r₁) * (x - r₂) * (x - r₃) := by
      intro x
      have h1 : a * x ^ 3 + b * x ^ 2 + c * x + d =
          (x - r₁) * (x - r₂) * (a * x + a * (r₁ + r₂) + b) := by
        linear_combination hr₁ + (x - r₁) * hr₂
      have hab : a * (b / a) = b := by
        have ha0 := ha.ne
        field_simp
      have h2 : a * (x - r₃) = a * x + a * (r₁ + r₂) + b := by
        rw [hr₃]
        linear_combination hab
      rw [h1, ← h2]
      ring
    have hPeq : P = C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) :=
      Polynomial.funext fun x => by
        rw [hev, hfac]
        simp
        ring
    have hroots : P.roots = {r₁} + {r₂} + {r₃} := by
      rw [hPeq, roots_C_mul _ ha.ne, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C,
        roots_X_sub_C]
      · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      · exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
          (X_sub_C_ne_zero _)
    -- signs at `0` and at `γ`
    have hA : 0 < -a * r₁ := mul_pos (neg_pos.2 ha) hr₁0
    have hd' : d = -a * r₁ * (r₂ * r₃) := by linear_combination hfac 0
    have hprod : 0 < r₂ * r₃ := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hcon]
    have hB : a * (γ - r₁) < 0 := mul_neg_of_neg_of_pos ha (sub_pos.2 hr₁γ)
    have hγ' : a * (γ - r₁) * ((γ - r₂) * (γ - r₃)) < 0 := by
      have := hfac γ
      nlinarith
    have hprod' : 0 < (γ - r₂) * (γ - r₃) := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hB.le hcon]
    by_cases hmem₂ : 0 < r₂ ∧ r₂ < γ
    · have hmem₃ : 0 < r₃ ∧ r₃ < γ := by
        constructor
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hmem₂.1.le hcon]
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hmem₂.2).le (sub_nonpos.2 hcon)]
      right
      simp [hroots, Multiset.filter_singleton, hmem₁, hmem₂, hmem₃]
    · have hmem₃ : ¬ (0 < r₃ ∧ r₃ < γ) := by
        rintro ⟨h3a, h3b⟩
        apply hmem₂
        constructor
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hcon h3a.le]
        · by_contra hcon
          push Not at hcon
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) (sub_pos.2 h3b).le]
      left
      simp [hroots, Multiset.filter_singleton, hmem₁, hmem₂, hmem₃]
  · push Not at hQ
    set Q : ℝ[X] := C a * X ^ 2 + C (a * r₁ + b) * X + C (a * r₁ ^ 2 + b * r₁ + c) with hQdef
    have hQev : ∀ x, Q.eval x = a * x ^ 2 + (a * r₁ + b) * x + (a * r₁ ^ 2 + b * r₁ + c) :=
      fun x => by simp [hQdef]
    have hPeq : P = (X - C r₁) * Q :=
      Polynomial.funext fun x => by
        rw [hev, eval_mul, hQev]
        simp
        linear_combination hr₁
    have hQne : Q ≠ 0 := by
      intro h0
      have := hQev 0
      rw [h0, eval_zero] at this
      exact hQ 0 (by linarith)
    have hQroots : Q.roots = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx =>
        hQ x (by rw [← hQev]; exact (mem_roots hQne).1 hx)
    left
    rw [hPeq, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hQne), roots_X_sub_C, hQroots,
      add_zero]
    simp [Multiset.filter_singleton, hmem₁]

end MathlibExt.Algebra.Polynomial.CubicRootsInInterval
