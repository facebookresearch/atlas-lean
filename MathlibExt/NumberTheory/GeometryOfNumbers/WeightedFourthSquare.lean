/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classify universal diagonal forms with three unit coefficients

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §15.11, Theorem 15.37 and Proposition 15.38, pp. 103–104.
-/

namespace Nat

private abbrev Four (d n : ℕ) := ∃ x y z w : ℕ, x^2 + y^2 + z^2 + d*w^2 = n

private lemma scaled {n d : ℕ} (a : ℕ) (h : Four d n) : Four d (4 ^ a * n) := by
  obtain ⟨x,y,z,w,rfl⟩ := h
  refine ⟨2^a*x,2^a*y,2^a*z,2^a*w, ?_⟩
  rw [show (4 : ℕ)^a = (2^a)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring

private lemma good {n : ℕ} (h₄ : n % 4 ≠ 0) (h₈ : n % 8 ≠ 7) :
    ∃ x y z : ℕ, x^2+y^2+z^2=n := by
  apply exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
  rintro ⟨a,b,rfl⟩; cases a with
  | zero => simp at h₈
  | succ a => rw [pow_succ', mul_assoc] at h₄; simp at h₄

private lemma add_weight {d n w : ℕ} (hw : d * w ^ 2 ≤ n) (h₄ : (n - d * w ^ 2) % 4 ≠ 0)
    (h₈ : (n - d * w ^ 2) % 8 ≠ 7) : Four d n := by
  obtain ⟨x,y,z,h⟩ := good h₄ h₈; exact ⟨x,y,z,w, by omega⟩

private theorem sevenClass {d : ℕ} (hd : 0 < d) (hd' : d ≤ 7) (b : ℕ) : Four d (8*b+7) := by
  interval_cases d
  · exact add_weight (w := 1) (by omega) (by omega) (by omega)
  · exact add_weight (w := 1) (by omega) (by omega) (by omega)
  · cases b with
    | zero => exact ⟨2,0,0,1,by decide⟩
    | succ b => exact add_weight (w := 2) (by omega) (by omega) (by omega)
  · exact add_weight (w := 1) (by omega) (by omega) (by omega)
  · exact add_weight (w := 1) (by omega) (by omega) (by omega)
  · exact add_weight (w := 1) (by omega) (by omega) (by omega)
  · match b with
    | 0 => exact ⟨0,0,0,1,by decide⟩
    | 1 => exact ⟨2,2,0,1,by decide⟩
    | 2 => exact ⟨4,0,0,1,by decide⟩
    | b+3 => exact add_weight (w := 2) (by omega) (by omega) (by omega)

/-- **Universal diagonal forms with three unit coefficients.** For positive integer $d$,
$x^2+y^2+z^2+dw^2$ represents every nonnegative integer precisely when $d\le7$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §15.11, Theorem 15.37 and Proposition 15.38, pp. 103–104. Natural coordinates are equivalent to integer coordinates for these forms; the converse for $d\ge8$ is derived here, since $7$ is not represented. -/
public theorem universal_fourth_weight_iff {d : ℕ} (hd : 0 < d) :
    (∀ n : ℕ, ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + d * w ^ 2 = n) ↔ d ≤ 7 := by
  constructor
  · intro h; by_contra! hn
    obtain ⟨x,y,z,w,H⟩ := h 7
    have hw : w = 0 := by
      by_contra! hw; have ht : 1 ≤ w^2 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_left d ht]
    subst w; simp only [Nat.reducePow, mul_zero, add_zero] at H
    exact not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares 7 ⟨x,y,z,H⟩
      ⟨0,0,by decide⟩
  · intro h n
    by_cases H : ∃ a b : ℕ, n = 4^a*(8*b+7)
    · obtain ⟨a,b,rfl⟩ := H; exact scaled a (sevenClass hd h b)
    · obtain ⟨x,y,z,h⟩ := exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n H
      exact ⟨x,y,z,0,by simpa using h⟩

/-- **The first nonuniversal fourth weight.** The nonnegative values of
$x^2+y^2+z^2+8w^2$ are exactly the integers not congruent to $7$ modulo $8$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §15.11, Theorem 15.37 and Proposition 15.38, pp. 103–104. -/
public theorem represented_fourth_weight_eight_iff (n : ℕ) :
    (∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + 8 * w ^ 2 = n) ↔ n % 8 ≠ 7 := by
  constructor
  · rintro ⟨x,y,z,w,rfl⟩ h
    have hm : (x^2+y^2+z^2)%8=7 := by omega
    exact not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares _ ⟨x,y,z,rfl⟩
      ⟨0,(x^2+y^2+z^2)/8, by simp; omega⟩
  · intro hn; by_cases H : ∃ a b : ℕ, n = 4^a*(8*b+7)
    · obtain ⟨a,b,rfl⟩ := H
      cases a with
      | zero => simp at hn
      | succ a =>
        obtain ⟨x,y,z,h⟩ := good (n := 8*b+5) (by omega) (by omega)
        rw [pow_succ, mul_assoc]; apply scaled a
        exact ⟨2*x,2*y,2*z,1,by nlinarith⟩
    · obtain ⟨x,y,z,h⟩ := exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n H
      exact ⟨x,y,z,0,by simpa using h⟩

end Nat
