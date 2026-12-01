/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.NegativeTriangle

/-!
# Tests for negative triangles in tripartite weighted graphs

Compute the edge totals independently of the triangle API, then use its public characterizations
for detection and all-pairs membership, including when no third vertex is available.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.NegativeTriangleTests

open Cslib.Algorithms.Lean.Matrix

private def A : Matrix Bool (Fin 2) (WithTop ℤ) :=
  Matrix.of fun i k => if i then ⊤ else if k = 0 then -3 else -2

private def B : Matrix (Fin 2) Unit (WithTop ℤ) := Matrix.of fun _ _ => 1

private def C : Matrix Bool Unit (WithTop ℤ) := Matrix.of fun _ _ => 1

private theorem negativeTotal : A false 0 + B 0 () + C false () = -1 := by decide

private theorem zeroTotal : A false 1 + B 1 () + C false () = 0 := by decide

private theorem missingA : ∀ k : Fin 2, A true k + B k () + C true () = ⊤ := by decide

example : IsNegativeTriangle A B C false () 0 := by
  rw [isNegativeTriangle_iff, negativeTotal]
  decide

example : ¬IsNegativeTriangle A B C false () 1 := by
  rw [isNegativeTriangle_iff, zeroTotal]
  exact lt_irrefl _

example (k : Fin 2) : ¬IsNegativeTriangle A B C true () k := by
  rw [isNegativeTriangle_iff, missingA k]
  decide

private def noB : Matrix (Fin 2) Unit (WithTop ℤ) := Matrix.of fun _ _ => ⊤

private def noC : Matrix Bool Unit (WithTop ℤ) := Matrix.of fun _ _ => ⊤

-- The triple that would have weight −1 also fails if either other edge is removed.
example : ¬IsNegativeTriangle A noB C false () 0 := by
  have total : A false 0 + noB 0 () + C false () = ⊤ := by decide
  rw [isNegativeTriangle_iff, total]
  decide

example : ¬IsNegativeTriangle A B noC false () 0 := by
  have total : A false 0 + B 0 () + noC false () = ⊤ := by decide
  rw [isNegativeTriangle_iff, total]
  decide

-- Exactly one ordered pair qualifies; its witness at 0 is negative and its other total is zero.
example : negativeTrianglePairs A B C = {(false, ())} := by
  ext ⟨i, j⟩
  cases j
  rw [mem_negativeTrianglePairs]
  cases i
  · rw [Set.mem_singleton_iff]
    refine ⟨fun _ => rfl, ?_⟩
    intro _
    refine ⟨0, (isNegativeTriangle_iff A B C false () 0).mpr ?_⟩
    rw [negativeTotal]
    decide
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, Bool.true_eq_false, false_and, iff_false]
    rintro ⟨k, hk⟩
    rw [isNegativeTriangle_iff, missingA k] at hk
    exact (not_lt_of_ge le_top) hk

example : HasNegativeTriangle A B C := by
  apply hasNegativeTriangle_iff.mpr
  refine ⟨(false, ()), mem_negativeTrianglePairs.mpr ⟨0, ?_⟩⟩
  rw [isNegativeTriangle_iff, negativeTotal]
  decide

private def emptyA : Matrix Bool Empty (WithTop ℤ) := Matrix.of fun _ k => k.elim

private def emptyB : Matrix Empty Unit (WithTop ℤ) := Matrix.of fun k _ => k.elim

example : negativeTrianglePairs emptyA emptyB C = ∅ := by
  ext ⟨i, j⟩
  rw [mem_negativeTrianglePairs, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, _⟩
  exact k.elim

example : ¬HasNegativeTriangle emptyA emptyB C := by
  rw [hasNegativeTriangle_iff]
  rintro ⟨⟨_, _⟩, hp⟩
  obtain ⟨k, _⟩ := mem_negativeTrianglePairs.mp hp
  exact k.elim

end CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.NegativeTriangleTests
