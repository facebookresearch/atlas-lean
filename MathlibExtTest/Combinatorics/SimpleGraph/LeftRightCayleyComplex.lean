/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.LeftRightCayleyComplex
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

open MathlibExt

namespace LeftRightCayleyComplexTest

abbrev CyclicFive := Multiplicative (ZMod 5)

private def a : CyclicFive := Multiplicative.ofAdd 1
private def b : CyclicFive := Multiplicative.ofAdd 2

private theorem closure_eq_top_of_powers (s : Finset CyclicFive) {x : CyclicFive}
    (hx : x ∈ s) (h : ∀ y : CyclicFive, ∃ n : Fin 5, x ^ (n : ℕ) = y) :
    Subgroup.closure (s : Set CyclicFive) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨n, rfl⟩ := h y
  exact Subgroup.pow_mem _ (Subgroup.subset_closure hx) _

private def complex : LeftRightCayleyComplex CyclicFive where
  A := {a, a⁻¹}
  B := {b, b⁻¹}
  symmetricA := by decide +kernel
  symmetricB := by decide +kernel
  one_notMem_A := by decide +kernel
  one_notMem_B := by decide +kernel
  generatesA := closure_eq_top_of_powers _ (x := a) (by decide +kernel) (by decide +kernel)
  generatesB := closure_eq_top_of_powers _ (x := b) (by decide +kernel) (by decide +kernel)
  card_eq := by decide +kernel
  no_conjugacy := by decide +kernel

private def leftOne : ↥complex.A := ⟨a, by decide +kernel⟩
private def rightTwo : ↥complex.B := ⟨b, by decide +kernel⟩
private def s : complex.RootedSquare := ⟨1, leftOne, rightTwo⟩

example : complex.leftGraph.Adj 1 a ∧ complex.rightGraph.Adj 1 b := by
  rw [complex.leftGraph_adj_iff, complex.rightGraph_adj_iff]
  exact ⟨⟨a, leftOne.property, mul_one a⟩, ⟨b, rightTwo.property, one_mul b⟩⟩

example : ¬complex.leftGraph.Adj 1 b := by
  rw [complex.leftGraph_adj_iff]
  decide +kernel

example : s.cornerVertex (false, false) = 1 ∧ s.cornerVertex (true, false) = a ∧
    s.cornerVertex (false, true) = b ∧
    s.cornerVertex (true, true) = Multiplicative.ofAdd (3 : ZMod 5) := by
  decide +kernel

example : complex.leftGraph.Adj 1 a ∧
    complex.leftGraph.Adj b (Multiplicative.ofAdd (3 : ZMod 5)) ∧
    complex.rightGraph.Adj 1 b ∧
    complex.rightGraph.Adj a (Multiplicative.ofAdd (3 : ZMod 5)) := by
  simp only [complex.leftGraph_adj_iff, complex.rightGraph_adj_iff]
  decide +kernel

example : complex.rightGraph.Adj (s.cornerVertex (true, false))
    (s.cornerVertex (true, true)) := s.boundary_adj.2.2.2

example {i j : Bool × Bool} (h : s.cornerVertex i = s.cornerVertex j) : i = j :=
  s.cornerVertex_injective h

example : complex.neighbor 1 (.inl leftOne) = a ∧
    complex.neighbor 1 (.inr rightTwo) = b ∧
    complex.neighbor 1 (.inl leftOne) ≠ complex.neighbor 1 (.inr rightTwo) := by
  decide +kernel

example : s.flipLeft.flipRight.cell = s.cell := by simp

example : s.cell.Contains (Multiplicative.ofAdd (3 : ZMod 5)) := by
  rw [s.contains_cell_iff]
  exact ⟨(true, true), by decide +kernel⟩

example : ¬s.cell.Contains (Multiplicative.ofAdd (4 : ZMod 5)) := by
  rw [s.contains_cell_iff]
  rintro ⟨⟨i, j⟩, eq⟩
  cases i <;> cases j <;> exact (by decide +kernel :
    ¬ _ = Multiplicative.ofAdd (4 : ZMod 5)) eq

example : Nat.card {q : complex.Square // q.Contains 1} = 4 := by
  rw [complex.card_incidentSquares]
  decide +kernel

private def leftDirection : Bool → ↥complex.A
  | false => leftOne
  | true => ⟨a⁻¹, by decide +kernel⟩

private def rightDirection : Bool → ↥complex.B
  | false => rightTwo
  | true => ⟨b⁻¹, by decide +kernel⟩

private def rootAtOne (p : Bool × Bool) : complex.RootedSquare :=
  ⟨1, leftDirection p.1, rightDirection p.2⟩

-- These four concrete cells are distinct without appealing to the cardinality formula.
example : Function.Injective (fun p : Bool × Bool => (rootAtOne p).cell) := by
  have labelInjective : ∀ p q : Bool × Bool,
      ((leftDirection p.1 : CyclicFive), (rightDirection p.2 : CyclicFive)) =
        ((leftDirection q.1 : CyclicFive), (rightDirection q.2 : CyclicFive)) → p = q := by
    decide +kernel
  intro p q h
  have he := LeftRightCayleyComplex.RootedSquare.eq_of_cell_eq_of_vertex_eq h rfl
  exact labelInjective p q (congrArg (fun t : complex.RootedSquare =>
    ((t.leftLabel : CyclicFive), (t.rightLabel : CyclicFive))) he)

-- Exhibit the square witnessing adjacency, rather than rewriting to the complete graph.
example : (complex.link 1).Adj (.inl leftOne) (.inr rightTwo) :=
  ⟨s, rfl, Or.inl ⟨rfl, rfl⟩⟩

example : ¬(complex.link 1).Adj (.inl leftOne) (.inl (leftDirection true)) := by
  rintro ⟨t, _, h | h⟩
  · cases h.2
  · cases h.2

end LeftRightCayleyComplexTest
