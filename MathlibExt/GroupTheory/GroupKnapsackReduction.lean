/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
import Mathlib.Algebra.Group.Basic

/-!
# Eliminating integer exponents in group knapsack

The positive and negative parts of an exponent give natural exponents on the
base and its inverse, respectively. Keeping each pair adjacent preserves the
order of the product even in a noncommutative group.
-/

public section

namespace GroupKnapsack

variable {G : Type*} [Group G] {n : ℕ}

/-- Integer-exponent knapsack is solvable exactly when the target is the ordered
product of adjacent pairs of natural powers of each base and its inverse. A
pair with exponents `p i` and `q i` represents the integer exponent
`(p i : ℤ) - (q i : ℤ)` at position `i`. No rearrangement of factors is needed. -/
theorem intSolvable_iff_split (bases : Fin n → G) (target : G) :
    IntSolvable bases target ↔ ∃ p q : Fin n → ℕ,
      (List.ofFn fun i => bases i ^ p i * (bases i)⁻¹ ^ q i).prod = target := by
  unfold IntSolvable
  constructor
  · rintro ⟨x, hx⟩
    let p (i : Fin n) := (x i).toNat
    let q (i : Fin n) := (-x i).toNat
    refine ⟨p, q, ?_⟩
    have heq : (fun i => bases i ^ p i * (bases i)⁻¹ ^ q i) = (fun i => bases i ^ x i) := by
      funext i
      have hi : x i = (p i : ℤ) - (q i : ℤ) := by
        dsimp [p, q]
        omega
      calc
        bases i ^ p i * (bases i)⁻¹ ^ q i =
            bases i ^ ((p i : ℤ) - (q i : ℤ)) := by
              simp only [zpow_sub, zpow_natCast, inv_pow]
        _ = bases i ^ x i := congrArg (fun e : ℤ => bases i ^ e) hi.symm
    exact (congrArg (fun f : Fin n → G => (List.ofFn f).prod) heq).trans hx
  · rintro ⟨p, q, h⟩
    refine ⟨fun i => (p i : ℤ) - (q i : ℤ), ?_⟩
    simpa only [zpow_sub, zpow_natCast, inv_pow] using h

end GroupKnapsack
