/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SignedStructuralBalance
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Boundary cases for structural balance -/

open SimpleGraph

-- On no vertices, vacuous triangle balance gives an inducing assignment without choosing a pivot.
example (σ : TopEdgeLabeling (Fin 0) Bool) : ∃ side, σ.IsInducedBy side := by
  apply σ.isTriangleBalanced_iff_exists_isInducedBy.mp
  intro x
  exact Fin.elim0 x

-- The full criterion applies at an unspecified size, without a positivity assumption on n.
example (n : ℕ) (σ : TopEdgeLabeling (Fin n) Bool) :
    σ.IsTriangleBalanced ↔ ∃ side, σ.IsInducedBy side :=
  σ.isTriangleBalanced_iff_exists_isInducedBy

-- On one vertex the constant assignment works for every signing.
example (σ : TopEdgeLabeling (Fin 1) Bool) : σ.IsInducedBy (fun _ ↦ false) := by
  intro x y h
  exact (h.ne (Subsingleton.elim x y)).elim

-- On two vertices either sign is allowed: no triangle can impose a condition on the edge.
example (σ : TopEdgeLabeling Bool Bool) : ∃ side, σ.IsInducedBy side := by
  apply σ.isTriangleBalanced_iff_exists_isInducedBy.mp
  intro x y z hxy hxz hyz
  have small : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact (small x y z hxy hxz hyz).elim

-- An all-positive signing on any complete graph permits the second class to be empty.
example {V : Type*} : EdgeLabeling.IsTriangleBalanced (fun _ ↦ false : TopEdgeLabeling V Bool) := by
  apply EdgeLabeling.IsInducedBy.isTriangleBalanced (side := fun _ ↦ false)
  intro _ _ _
  rfl

-- Two friendly pairs, with all four cross-pair edges negative.
private def twoPairs : TopEdgeLabeling (Fin 4) Bool :=
  fun e ↦ decide (e.1 ≠ s(0, 1) ∧ e.1 ≠ s(2, 3))

example : twoPairs.IsTriangleBalanced := by
  unfold EdgeLabeling.IsTriangleBalanced
  decide

example : List.map (twoPairs.pivotSide 0) [0, 1, 2, 3] = [false, false, true, true] := by
  decide

-- Either odd parity fails on a triangle. A single negative edge already rules out a split.
private def oneNegative : TopEdgeLabeling (Fin 3) Bool := fun e ↦ decide (e.1 = s(0, 1))

example : ¬ ∃ side, oneNegative.IsInducedBy side := by
  rw [← oneNegative.isTriangleBalanced_iff_exists_isInducedBy]
  unfold EdgeLabeling.IsTriangleBalanced
  decide

example : ¬ EdgeLabeling.IsTriangleBalanced (fun _ ↦ true : TopEdgeLabeling (Fin 3) Bool) := by
  unfold EdgeLabeling.IsTriangleBalanced
  decide

-- On the chordless square only edge 30 is negative. There is no triangle to detect it.
private def signedSquare : (cycleGraph 4).EdgeLabeling Bool := fun e ↦ decide (e.1 = s(3, 0))

example : signedSquare.IsTriangleBalanced ∧ ¬ ∃ side, signedSquare.IsInducedBy side := by
  constructor
  · have noTriangle : ∀ x y z, (cycleGraph 4).Adj x y → (cycleGraph 4).Adj x z →
        (cycleGraph 4).Adj y z → False := by decide
    intro x y z hxy hxz hyz
    exact (noTriangle x y z hxy hxz hyz).elim
  · intro ⟨side, h⟩
    have h01 := h (x := 0) (y := 1) (by decide)
    have h12 := h (x := 1) (y := 2) (by decide)
    have h23 := h (x := 2) (y := 3) (by decide)
    have h30 := h (x := 3) (y := 0) (by decide)
    change false = (side 0 ^^ side 1) at h01
    change false = (side 1 ^^ side 2) at h12
    change false = (side 2 ^^ side 3) at h23
    change true = (side 3 ^^ side 0) at h30
    rw [bne_eq_false_iff_eq.mp h01.symm, bne_eq_false_iff_eq.mp h12.symm,
      bne_eq_false_iff_eq.mp h23.symm, Bool.xor_self] at h30
    contradiction
