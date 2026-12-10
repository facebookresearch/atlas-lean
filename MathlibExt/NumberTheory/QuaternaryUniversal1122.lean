/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.LinearCombination

/-!
# Universality of the diagonal form with coefficients 1, 1, 2, 2

## References

* J. I. Deutsch, [*A quaternionic proof of the universality of some quadratic forms*](https://arxiv.org/abs/math/0406429),
  §5, Theorem 16, preprint p. 10.
-/

namespace MetaMathlibExt

private lemma pair {u v : ℤ} (h : u % 2 = v % 2) :
    ∃ c d : ℤ, u ^ 2 + v ^ 2 = 2 * c ^ 2 + 2 * d ^ 2 := by
  let c := (u + v) / 2
  let d := (u - v) / 2
  have hc : u + v = 2 * c := by dsimp [c]; omega
  have hd : u - v = 2 * d := by dsimp [d]; omega
  refine ⟨c, d, ?_⟩
  nlinarith only [congrArg (fun z : ℤ ↦ z ^ 2) hc, congrArg (fun z : ℤ ↦ z ^ 2) hd]

/-- **Universality of the form $(1,1,2,2)$.** Every natural number $n$ can be written
as $n=a^2+b^2+2c^2+2d^2$ with $a,b,c,d$ integers.

Source: J. I. Deutsch, [*A quaternionic proof of the universality of some quadratic forms*](https://arxiv.org/abs/math/0406429),
§5, Theorem 16, preprint p. 10; zero is included by taking all coordinates zero. -/
public theorem quaternary_universal_1122 (n : ℕ) :
    ∃ a b c d : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 + 2 * c ^ 2 + 2 * d ^ 2 := by
  obtain ⟨w, x, y, z, h⟩ := Nat.sum_four_squares n
  have he : (w : ℤ) ^ 2 + (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = n := by exact_mod_cast h
  rcases (show (w : ℤ) % 2 = (x : ℤ) % 2 ∨ (w : ℤ) % 2 = (y : ℤ) % 2 ∨
      (x : ℤ) % 2 = (y : ℤ) % 2 by omega) with h | h | h
  · obtain ⟨c,d,hd⟩ := pair h; exact ⟨y,z,c,d,by linarith⟩
  · obtain ⟨c,d,hd⟩ := pair h; exact ⟨x,z,c,d,by linarith⟩
  · obtain ⟨c,d,hd⟩ := pair h; exact ⟨w,z,c,d,by linarith⟩

end MetaMathlibExt
