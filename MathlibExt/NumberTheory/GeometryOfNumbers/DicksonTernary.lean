/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Determine the exceptions of two Ramanujan–Dickson ternary forms

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §15.12, Theorems 15.39 and 15.40, pp. 105–106.
-/

namespace Nat

private abbrev Three (n : ℕ) := ∃ x y z : ℤ, x^2+y^2+z^2 = n

private theorem three_iff (n : ℕ) : Three n ↔ ¬ ∃ a b : ℕ, n = 4^a*(8*b+7) := by
  constructor
  · rintro ⟨x,y,z,h⟩; apply not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares
    have ab (t : ℤ) : |t|^2 = t^2 := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_sq]
    exact ⟨x.natAbs, y.natAbs, z.natAbs, by
      exact_mod_cast (by simpa only [Int.natCast_natAbs, ab] using h :
        (x.natAbs : ℤ)^2+(y.natAbs : ℤ)^2+(z.natAbs : ℤ)^2 = (n : ℤ))⟩
  · intro H; obtain ⟨x,y,z,h⟩ := exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n H
    exact ⟨x,y,z,by exact_mod_cast h⟩

private theorem half_pair {x y : ℤ} (h : x % 2 = y % 2) :
    ∃ u v : ℤ, x = u+v ∧ y = u-v := ⟨(x+y)/2,(x-y)/2,by omega,by omega⟩

private lemma from_even {n : ℕ} {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 2 * n)
    (hxy : x % 2 = y % 2) (hz : z % 2 = 0) : ∃ u v w : ℤ, u^2+v^2+2*w^2=n := by
  obtain ⟨u,v,rfl,rfl⟩ := half_pair hxy
  refine ⟨u,v,z/2,?_⟩
  have e : z = 2*(z/2) := by omega
  conv at h => lhs; rw [e]
  nlinarith

/-- **Dickson's $(1,1,2)$ ternary form.** The integers $n\ge0$ not represented by
$x^2+y^2+2z^2$ are exactly $2\cdot4^a(8b+7)$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015,
§15.12, Theorem 15.39, p. 105 (states the criterion for positive integers; the Lean theorem
also includes zero). -/
public theorem dickson_one_one_two (n : ℕ) : (∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2*z^2 = n) ↔
    ¬ ∃ a b : ℕ, n = 2 * 4 ^ a * (8*b+7) := by
  have H : (∃ x y z : ℤ, x^2+y^2+2*z^2=n) ↔ Three (2*n) := by
    constructor
    · rintro ⟨x,y,z,h⟩; refine ⟨x+y,x-y,2*z,?_⟩; push_cast; linear_combination 2*h
    · rintro ⟨x,y,z,h⟩; push_cast at h
      have par (u : ℤ) : u^2%2 = u%2 := by
        rw [pow_two, Int.mul_emod]
        rcases (by omega : u%2=0 ∨ u%2=1) with e | e <;> rw [e] <;> decide
      have px := par x; have py := par y; have pz := par z
      by_cases hz : z%2=0
      · exact from_even h (by omega) hz
      by_cases hy : y%2=0
      · exact from_even (x := x) (y := z) (z := y) (by linarith) (by omega) hy
      · exact from_even (x := y) (y := z) (z := x) (by linarith) (by omega) (by omega)
  rw [H,three_iff]; apply not_congr; constructor
  · rintro ⟨a,b,h⟩; cases a with
    | zero => simp at h; omega
    | succ a => refine ⟨a,b,?_⟩; rw [pow_succ] at h; nlinarith
  · rintro ⟨a,b,rfl⟩; exact ⟨a+1,b,by rw [pow_succ]; ring⟩

/-- **Dickson's $(1,2,2)$ ternary form.** The integers $n\ge0$ not represented by
$x^2+2y^2+2z^2$ are exactly $4^a(8b+7)$, the same exceptions as for three squares.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015,
§15.12, Theorem 15.40, pp. 105–106 (states the criterion for positive integers; the Lean
theorem also includes zero). -/
public theorem dickson_one_two_two (n : ℕ) : (∃ x y z : ℤ, x ^ 2 + 2*y^2 + 2*z^2 = n) ↔
    ¬ ∃ a b : ℕ, n = 4 ^ a * (8*b+7) := by
  rw [← three_iff]; constructor
  · rintro ⟨x,y,z,h⟩; exact ⟨x,y+z,y-z,by linear_combination h⟩
  · rintro ⟨x,y,z,h⟩
    have mk (u v w : ℤ) (he : u^2+v^2+w^2=n) (hv : v%2=w%2) :
        ∃ a b c : ℤ, a^2+2*b^2+2*c^2=n := by
      obtain ⟨b,c,rfl,rfl⟩ := half_pair hv; exact ⟨u,b,c,by linear_combination he⟩
    by_cases hh : y%2=z%2
    · exact mk x y z h hh
    by_cases hh' : x%2=z%2
    · exact mk y x z (by linarith) hh'
    · exact mk z x y (by linarith) (by omega)

end Nat
