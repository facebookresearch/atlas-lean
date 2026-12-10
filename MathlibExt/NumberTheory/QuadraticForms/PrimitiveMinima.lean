/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Reduced
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial values of reduced binary quadratic forms

## References

* Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf), Math 4527, Spring 2021, proposition on inequivalence of reduced forms, part 1 and proof, PDF pp. 16–18.
-/

namespace BinaryQuadraticForm

private lemma lower_off_axes {a b c x y : ℤ} (h : IsGaussReduced a b c) (hx : x ≠ 0) (hy : y ≠ 0) :
    a + c - |b| ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have ha : |b| ≤ a := h.2.2.1
  have hc : |b| ≤ c := ha.trans h.2.2.2.1
  have hX : 1 ≤ |x| := Int.one_le_abs hx
  have hY : 1 ≤ |y| := Int.one_le_abs hy
  have hXY : 1 ≤ |x| * |y| := one_le_mul_of_one_le_of_one_le hX hY
  have hq : 1 ≤ x ^ 2 - |x| * |y| + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hcross := neg_abs_le (b * x * y)
  rw [abs_mul, abs_mul] at hcross
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (one_le_pow₀ hX (n := 2))),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (one_le_pow₀ hY (n := 2))),
    mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hq), sq_abs x, sq_abs y]

/-- **First primitive values of a reduced form.** Let $ax^2+bxy+cy^2$ be a positive-definite
Gauss-reduced integral binary form. The set of values it takes on coprime integer pairs up to
and including $a+c-|b|$ is $\{a,c,a+c-|b|\}$. Entries in this set can coincide.

The source assumes the discriminant is that of a quadratic integer ring; this exact form for every
reduced positive-definite form is derived here.

Source: Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf),
PDF pp. 16–18, proposition on inequivalence of reduced forms, part 1. -/
public theorem IsGaussReduced.primitive_values_le {a b c : ℤ} (h : IsGaussReduced a b c) :
    {t : ℤ | t ≤ a + c - |b| ∧ ∃ x y : ℤ, Int.gcd x y = 1 ∧
        a * x ^ 2 + b * x * y + c * y ^ 2 = t} = {a, c, a + c - |b|} := by
  have hab : |b| ≤ a := h.2.2.1
  have hac : a ≤ c := h.2.2.2.1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, x, y, hg, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [Int.gcd_zero_left] at hg
      have hy : y = 1 ∨ y = -1 := by omega
      rcases hy with rfl | rfl <;> simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [Int.gcd_zero_right] at hg
      have hx : x = 1 ∨ x = -1 := by omega
      rcases hx with rfl | rfl <;> simp
    exact Or.inr (Or.inr (le_antisymm ht (lower_off_axes h hx hy)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, 1, 0, by decide, by ring⟩
    · exact ⟨by omega, 0, 1, by decide, by ring⟩
    · refine ⟨le_rfl, 1, if 0 ≤ b then -1 else 1, by simp, ?_⟩
      split_ifs with hb
      · rw [abs_of_nonneg hb]; ring
      · rw [abs_of_neg (lt_of_not_ge hb)]; ring

end BinaryQuadraticForm
