/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Ring

/-!
# The three-dimensional Dirichlet hyperbola decomposition
-/

namespace ArithmeticFunction
open Finset

private lemma mul_vanish {f g : ArithmeticFunction ℤ} {a b : ℕ}
    (hf : ∀ m < a, f m = 0) (hg : ∀ m < b, g m = 0) : ∀ n < a*b, (f*g) n = 0 := by
  intro n hn; rw [ArithmeticFunction.mul_apply]; apply sum_eq_zero; intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h : x.1 < a
  · rw [hf _ h, zero_mul]
  · have h' : x.2 < b := by
      by_contra! H; have := Nat.mul_le_mul (le_of_not_gt h) H; omega
    rw [hg _ h', mul_zero]

/-- **Three-factor hyperbola decomposition.** Let $Z$ be the arithmetic function equal to one
on positive integers, and let $D$ agree with $Z$ through $y$ and vanish thereafter. Below
$(y+1)^3$, the ternary divisor function $Z^{*3}$ equals $3D*Z^{*2}-3D^{*2}*Z+D^{*3}$, with
all products interpreted as Dirichlet convolutions.

Source: posed as an exercise in T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §3, Exercise 42, hint following (54)–(56). The exact inclusion-exclusion identity is derived here; no asymptotic error term is asserted. -/
public theorem ternary_hyperbola {y n : ℕ} (hn : n < (y + 1) ^ 3) :
    let Z : ArithmeticFunction ℤ := zeta
    let D : ArithmeticFunction ℤ := ⟨fun m => if m ≤ y then Z m else 0, by simp⟩
    (Z ^ 3) n = 3 * (D * Z ^ 2) n - 3 * (D ^ 2 * Z) n + (D ^ 3) n := by
  dsimp only
  let Z : ArithmeticFunction ℤ := zeta
  let D : ArithmeticFunction ℤ := ⟨fun m => if m ≤ y then Z m else 0, by simp⟩
  have h : ∀ m < y+1, (Z-D) m = 0 := by
    intro m hm; change Z m - (if m ≤ y then Z m else 0) = 0
    simp [show m ≤ y by omega]
  have hz := mul_vanish (mul_vanish h h) h n (by simpa only [pow_succ, pow_zero, one_mul] using hn)
  have hpoly : Z^3 = (Z-D)*(Z-D)*(Z-D) + (D*Z^2 + D*Z^2 + D*Z^2) -
      (D^2*Z + D^2*Z + D^2*Z) + D^3 := by ring
  change (Z ^ 3) n = _
  rw [hpoly, add_apply, sub_apply, add_apply, hz, zero_add]
  simp only [add_apply]; change _ = 3 * (D * Z^2) n - 3 * (D^2 * Z) n + (D^3) n; ring

end ArithmeticFunction
