/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Lower bounds for the Gamma function on half-integer vertical lines

On the line `Re s = 1/2`, the reflection formula `Γ(s) Γ(1 - s) = π / sin (π s)` and
`Γ(conj s) = conj (Γ s)` give `‖Γ(1/2 + t i)‖ ^ 2 = π / cosh (π t)`, so
`‖Γ(1/2 + t i)‖ ≥ √π e^{-π|t|/2}`. The recursion `Γ(s + 1) = s Γ(s)` moves this to the line
`Re s = n + 1/2` for every integer `n`: when `|t| ≥ 1`, a step to the right does not decrease
`‖Γ‖`, and a step to the left, from the line `Re s = -m + 1/2` to the line `Re s = -m - 1/2`,
loses at most a factor `(m + 2) |t|`.
-/

namespace Complex

open Real

-- `‖Γ(1/2 + t i)‖ ^ 2 = π / cosh (π t)`, from the reflection formula at `1/2 + t i`.
private theorem norm_Gamma_one_half_add_sq (t : ℝ) :
    ‖Gamma (1 / 2 + t * I)‖ ^ 2 = π / Real.cosh (π * t) := by
  have h1 : (1 : ℂ) - (1 / 2 + t * I) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  have hs : sin (π * (1 / 2 + t * I)) = (Real.cosh (π * t) : ℂ) := by
    rw [show (π : ℂ) * (1 / 2 + t * I) = π / 2 + ((π * t : ℝ) : ℂ) * I by push_cast; ring,
      sin_add, sin_pi_div_two, cos_pi_div_two, cos_mul_I, ofReal_cosh]
    ring
  have h := Gamma_mul_Gamma_one_sub (1 / 2 + t * I)
  rw [h1, Gamma_conj, mul_conj, normSq_eq_norm_sq, hs] at h
  exact_mod_cast h

-- `√π e^{-π|t|/2} ≤ ‖Γ(1/2 + t i)‖` for every real `t`.
private theorem sqrt_pi_mul_exp_le_norm_Gamma_one_half_add (t : ℝ) :
    √π * Real.exp (-(π / 2) * |t|) ≤ ‖Gamma (1 / 2 + t * I)‖ := by
  have hc : Real.cosh (π * t) ≤ Real.exp (π * |t|) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    have h0 : 0 ≤ π * |t| := by positivity
    have : Real.exp (-(π * |t|)) ≤ Real.exp (π * |t|) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hcpos := Real.cosh_pos (π * t)
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_Gamma_one_half_add_sq, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul,
    le_div_iff₀ hcpos]
  calc π * Real.exp ((2 : ℕ) * (-(π / 2) * |t|)) * Real.cosh (π * t)
      ≤ π * Real.exp ((2 : ℕ) * (-(π / 2) * |t|)) * Real.exp (π * |t|) := by gcongr
    _ = π := by
      rw [mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
      simp

-- On `|Im s| ≥ 1`, one step to the right does not decrease `‖Γ‖`.
private theorem norm_Gamma_le_norm_Gamma_add_one_of_one_le_abs_im {s : ℂ} (hs : 1 ≤ |s.im|) :
    ‖Gamma s‖ ≤ ‖Gamma (s + 1)‖ := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  rw [Gamma_add_one s hs0, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (hs.trans (abs_im_le_norm s))

-- The lines `Re s = k + 1/2` with `k` a natural number.
private theorem le_norm_Gamma_nat_add_half (k : ℕ) (t : ℝ) (ht : 1 ≤ |t|) :
    √π * Real.exp (-(π / 2) * |t|) ≤ ‖Gamma ((k : ℂ) + 1 / 2 + t * I)‖ := by
  induction k with
  | zero => simpa using sqrt_pi_mul_exp_le_norm_Gamma_one_half_add t
  | succ k ih =>
    refine ih.trans ?_
    have h := norm_Gamma_le_norm_Gamma_add_one_of_one_le_abs_im
      (s := (k : ℂ) + 1 / 2 + t * I) (by simpa using ht)
    convert h using 3
    push_cast
    ring

-- The lines `Re s = -m + 1/2` with `m` a natural number.
private theorem le_norm_Gamma_neg_nat_add_half (m : ℕ) (t : ℝ) (ht : 1 ≤ |t|) :
    √π / ((m + 1).factorial : ℝ) * (|t| ^ m)⁻¹ * Real.exp (-(π / 2) * |t|) ≤
      ‖Gamma (-(m : ℂ) + 1 / 2 + t * I)‖ := by
  have ht0 : 0 < |t| := one_pos.trans_le ht
  induction m with
  | zero => simpa using sqrt_pi_mul_exp_le_norm_Gamma_one_half_add t
  | succ m ih =>
    set s : ℂ := -((m + 1 : ℕ) : ℂ) + 1 / 2 + t * I with hs_def
    have hsre : s.re = -(m : ℝ) - 1 / 2 := by simp [s]; ring
    have hsim : s.im = t := by simp [s]
    have hs0 : s ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      rw [hsim] at this
      simp [this] at ht
      linarith
    have hs1 : s + 1 = -(m : ℂ) + 1 / 2 + t * I := by simp [s]; ring
    have hnorm : ‖s‖ ≤ ((m : ℝ) + 2) * |t| := by
      refine (norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsre, hsim, abs_of_neg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hG : ‖Gamma (-(m : ℂ) + 1 / 2 + t * I)‖ = ‖s‖ * ‖Gamma s‖ := by
      rw [← hs1, Gamma_add_one s hs0, norm_mul]
    have hpos : 0 < ((m : ℝ) + 2) * |t| := by positivity
    have key : ‖Gamma (-(m : ℂ) + 1 / 2 + t * I)‖ ≤ ((m : ℝ) + 2) * |t| * ‖Gamma s‖ := by
      rw [hG]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    have := ih.trans key
    rw [← div_le_iff₀' hpos] at this
    refine le_trans (le_of_eq ?_) this
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

/-- **Lower bound for the Gamma function on half-integer vertical lines.** For every integer
$n$ there are constants $c > 0$ and $A \ge 0$ such that
$\lvert\Gamma(n + 1/2 + it)\rvert \ge c\,\lvert t\rvert^{-A} e^{-\pi \lvert t\rvert / 2}$
for every real $t$ with $\lvert t\rvert \ge 1$. -/
public theorem exists_le_norm_Gamma_int_add_half (n : ℤ) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ |t| →
      c * |t| ^ (-A) * Real.exp (-(π / 2) * |t|) ≤ ‖Gamma ((n : ℂ) + 1 / 2 + t * I)‖ := by
  cases n with
  | ofNat k =>
    refine ⟨√π, 0, by positivity, le_rfl, fun t ht => ?_⟩
    simpa using le_norm_Gamma_nat_add_half k t ht
  | negSucc m =>
    refine ⟨√π / ((m + 1 + 1).factorial : ℝ), (m + 1 : ℕ), by positivity, by positivity,
      fun t ht => ?_⟩
    have h := le_norm_Gamma_neg_nat_add_half (m + 1) t ht
    rw [Real.rpow_neg (abs_nonneg t), Real.rpow_natCast]
    convert h using 4
    push_cast [Int.cast_negSucc]
    ring

end Complex
