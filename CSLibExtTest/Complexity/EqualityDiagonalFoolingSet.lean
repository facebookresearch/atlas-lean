/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.EqualityDiagonalFoolingSet

/-!
# Tests for the diagonal fooling set for equality

* For two-bit strings, every cover of the `1`-fiber of equality by monochromatic-`1`
  rectangles has at least four entries.
* The cover by the singleton diagonal rectangles attains the bound.
* With the protocol fooling-set bound, the diagonal gives `2 ^ n ≤ 2 ^ D(EQ_n)`, including
  for `n = 0`.
-/

@[expose] public section

namespace Cslib.Complexity.EqualityDiagonalFoolingSetTests

open MathlibExt.Computability.CommunicationComplexity
open Cslib.Complexity.FoolingSet

/-- Covers of the `1`-fiber of equality on two-bit strings have at least four rectangles. -/
example (rects : List (Finset (Fin 2 → Bool) × Finset (Fin 2 → Bool)))
    (hmono : ∀ r ∈ rects, RectMono (fun p => eqFn 2 p.1 p.2) r.1 r.2)
    (hcover : ∀ x y, eqFn 2 x y = true → ∃ r ∈ rects, x ∈ r.1 ∧ y ∈ r.2) :
    4 ≤ rects.length :=
  (eq_diagonal_fooling_set 2).2.2 rects hmono hcover

/-- The singleton diagonal rectangles `{x} × {x}` are monochromatic-`1` and cover the
`1`-fiber, so the bound `2 ^ n` is attained. -/
example (n : ℕ) :
    let rects := (Finset.univ : Finset (Fin n → Bool)).toList.map fun x => ({x}, {x})
    (∀ r ∈ rects, RectMono (fun p => eqFn n p.1 p.2) r.1 r.2) ∧
      (∀ x y, eqFn n x y = true → ∃ r ∈ rects, x ∈ r.1 ∧ y ∈ r.2) ∧
      rects.length = 2 ^ n := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr x hx y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
    simp only [Finset.mem_singleton] at hx hy
    simp [eqFn, hx, hy]
  · intro x y hxy
    have : x = y := by simpa [eqFn] using hxy
    exact ⟨({x}, {x}), List.mem_map.2 ⟨x, by simp, rfl⟩, by simp, by simp [this]⟩
  · simp

/-- The diagonal fooling set with the protocol bound gives `2 ^ n ≤ 2 ^ D(EQ_n)`. -/
example (n : ℕ) : 2 ^ n ≤ 2 ^ commComplexity (eqFn n) := by
  obtain ⟨hS, hcard, -⟩ := eq_diagonal_fooling_set n
  exact hcard ▸ card_le_two_pow_commComplexity hS

end Cslib.Complexity.EqualityDiagonalFoolingSetTests
