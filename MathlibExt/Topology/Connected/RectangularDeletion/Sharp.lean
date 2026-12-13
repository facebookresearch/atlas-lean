/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Moves
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp number of coordinate-sheet moves
-/

public section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} (C A : ∀ i, Set (X i))

/-- **Two sheet moves suffice exactly when the fixed-coordinate requirements are compatible.**
In the surviving part of a product of sets, a route of at most two moves that each fix a surviving
coordinate exists exactly when one surviving coordinate value is already shared, or $x$ and $y$
have surviving values at distinct indices. The intermediate tuple must stay in the given product.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem two_moves_iff {x y : ∀ i, X i} (hx : x ∈ univ.pi C) (hy : y ∈ univ.pi C) :
    (∃ z ∈ univ.pi C, shared A x z ∧ shared A z y) ↔
      shared A x y ∨ ∃ i j, i ≠ j ∧ x i ∉ A i ∧ y j ∉ A j := by
  classical
  constructor
  · rintro ⟨z, _, ⟨i, hxi, hi⟩, j, hjy, hj⟩
    by_cases h : i = j
    · subst j; exact Or.inl ⟨i, hxi.trans hjy, hi⟩
    · exact Or.inr ⟨i, j, h, hi, hjy ▸ hj⟩
  · rintro (s | ⟨i, j, ne, hi, hj⟩)
    · obtain ⟨k, hk, out⟩ := s; exact ⟨x, hx, ⟨k, rfl, out⟩, k, hk, out⟩
    · refine ⟨update y i (x i), ?_, ⟨i, by simp, hi⟩, j, update_of_ne ne.symm .., ?_⟩
      · exact (update_mem_pi_iff_of_mem hy).mpr (hx i)
      · simpa [update_of_ne ne.symm] using hj

-- Coordinates (1,0) and (2,0) outside the origin in the real plane need three sheet moves.
-- This lower bound is for the stated move rule, not for arbitrary paths avoiding the origin.
lemma three_necessary :
    let A := fun _ : Bool => ({(0 : ℝ)} : Set ℝ)
    let C := fun _ : Bool => (univ : Set ℝ)
    let x := fun i : Bool => if i then (0 : ℝ) else 1
    let y := fun i : Bool => if i then (0 : ℝ) else 2
    (∃ p ∈ univ.pi C, ∃ q ∈ univ.pi C, shared A x p ∧ shared A p q ∧ shared A q y) ∧
      ¬ ∃ p ∈ univ.pi C, shared A x p ∧ shared A p y := by
  intro A C x y
  have two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j :=
    ⟨false, ⟨1, trivial, by norm_num [A]⟩, true, ⟨1, trivial, by norm_num [A]⟩, by decide⟩
  have hx : x ∈ univ.pi C \ univ.pi A := ⟨fun _ _ => trivial,
    (outside_iff A).mpr ⟨false, by norm_num [x, A]⟩⟩
  have hy : y ∈ univ.pi C \ univ.pi A := ⟨fun _ _ => trivial,
    (outside_iff A).mpr ⟨false, by norm_num [y, A]⟩⟩
  refine ⟨three_moves C A two hx hy, ?_⟩; rw [two_moves_iff C A hx.1 hy.1]
  simp [shared, x, y, A]

end Topology.RectangularDeletion
