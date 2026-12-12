/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perimeter and area divisibility in Heronian triangles

If the perimeter were odd, all four signed factors in the denominator-cleared Heron formula
would be odd. With the perimeter even we can instead write the area square as
$(x+y+z)xyz$, where $x,y,z$ are the three differences between semiperimeter and side.
The obstructions modulo four and three then force the area to be even and divisible by three.

## References

* J. Fricke, *On Heron Simplices and Integer Embedding*, §1.1, Propositions 1.1–1.3,
  pp. 1–2, [arXiv:math/0112239v1](https://arxiv.org/abs/math/0112239v1).
-/

namespace MathlibExt.NumberTheory

/-- **Even perimeter and area divisible by six.** For integral sides $a,b,c$ and area $K$
satisfying $16K^2=(a+b+c)(-a+b+c)(a-b+c)(a+b-c)$, the perimeter is divisible by two and
$6$ divides $K$.

Source: J. Fricke, *On Heron Simplices and Integer Embedding*, §1.1, Propositions 1.1–1.3,
pp. 1–2, [arXiv:math/0112239v1](https://arxiv.org/abs/math/0112239v1); the version for all integers satisfying the Heron equation is derived here. -/
public theorem heron_perimeter_area_dvd {a b c K : ℤ}
    (h : 16 * K ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) :
    2 ∣ a + b + c ∧ 6 ∣ K := by
  have reduce (m : ℕ) := congrArg (fun z : ℤ ↦ (z : ZMod m)) h
  have h2 := reduce 2
  push_cast at h2
  have test2 : ∀ a b c k : ZMod 2,
      16 * k ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) →
      a + b + c = 0 := by decide
  have heven : (2 : ℤ) ∣ a + b + c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
    push_cast; exact test2 _ _ _ _ h2)
  obtain ⟨s, hs⟩ := heven
  let x := s - a
  let y := s - b
  let z := s - c
  have hk : K ^ 2 = (x + y + z) * x * y * z := by
    have sum : x + y + z = s := by dsimp [x, y, z]; omega
    have hx : -a + b + c = 2 * x := by dsimp [x]; omega
    have hy : a - b + c = 2 * y := by dsimp [y]; omega
    have hz : a + b - c = 2 * z := by dsimp [z]; omega
    rw [hs, hx, hy, hz] at h
    rw [sum]; linarith only [h]
  have modEqn (m : ℕ) : (K : ZMod m) ^ 2 = (x + y + z) * x * y * z := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul] using
      congrArg (fun t : ℤ ↦ (t : ZMod m)) hk
  have test3 : ∀ x y z k : ZMod 3, k ^ 2 = (x + y + z) * x * y * z → k = 0 := by decide
  have test4 : ∀ x y z k : ZMod 4, k ^ 2 = (x + y + z) * x * y * z → 2 * k = 0 := by decide
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd K 3).mp (test3 _ _ _ _ (modEqn 3))
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * K) 4).mp (by
    push_cast; exact test4 _ _ _ _ (modEqn 4))
  exact ⟨⟨s, hs⟩, by omega⟩

end MathlibExt.NumberTheory
