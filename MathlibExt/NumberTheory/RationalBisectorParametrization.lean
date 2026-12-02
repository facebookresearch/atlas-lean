/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rational parametrization of the bisector equation

The integer hypotheses ensure that every denominator in Hirotsu's two parametric solutions is
nonzero. Clearing these denominators gives polynomial identities over the rationals.
-/

namespace MetaMathlibExt

/-- **Parametric rational solutions of the bisector equation.** Let $l, m, n$ be integers with
$|l| \ne |m|$, $l m \ne n^2$ and $l m n \ne 0$, and put
$$a = \frac{l^2 - n^2}{2 l n}, \qquad b = \frac{m^2 - n^2}{2 m n}.$$
Then each of the rational numbers
$$c = \frac{l m - n^2}{(l + m) n} \qquad \text{and} \qquad c = -\frac{(l + m) n}{l m - n^2}$$
satisfies $(a - c)^2 (b^2 + 1) = (b - c)^2 (a^2 + 1)$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 1, converse
for (2) (`integers-2024-A111-thm-1`). -/
public theorem bisector_equation_form_two (l m n : ℤ) (hlm : |l| ≠ |m|)
    (hn2 : l * m ≠ n ^ 2) (h0 : l * m * n ≠ 0) :
    let a : ℚ := ((l : ℚ) ^ 2 - n ^ 2) / (2 * l * n)
    let b : ℚ := ((m : ℚ) ^ 2 - n ^ 2) / (2 * m * n)
    ∀ c ∈ ({((l : ℚ) * m - n ^ 2) / ((l + m) * n), -(((l : ℚ) + m) * n) / (l * m - n ^ 2)} :
        Set ℚ), (a - c) ^ 2 * (b ^ 2 + 1) = (b - c) ^ 2 * (a ^ 2 + 1) := by
  have hl : (l : ℚ) ≠ 0 := by exact_mod_cast (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul h0)
  have hadd : (l : ℚ) + m ≠ 0 := by
    have hz : l + m ≠ 0 := by
      intro h
      exact hlm (by rw [show l = -m by omega, abs_neg])
    exact_mod_cast hz
  have hsub : (l : ℚ) * m - n ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn2
  dsimp only
  intro c hc
  rcases hc with rfl | hc
  · field_simp [hl, hm, hn, hadd]
    ring
  · have := Set.mem_singleton_iff.mp hc
    subst c
    field_simp [hl, hm, hn, hsub]
    ring

end MetaMathlibExt
