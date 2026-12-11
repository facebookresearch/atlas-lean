/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CFNMolecularClockPolytope

/-!
# Small CFN molecular clock trees
-/

@[expose] public section

namespace CFNMolecularClockTest

open CFNMolecularClock BinaryTree

private abbrev cherry : BinaryTree Unit := node () nil nil
private abbrev fork : BinaryTree Unit := node () cherry cherry

example : Realizes cherry (fun _ => true) false :=
  ⟨true, true, rfl, rfl, trivial, trivial⟩

example : ¬ Realizes cherry (fun _ => true) true := by
  rintro ⟨a, b, h, h', -⟩
  cases a <;> cases b <;> contradiction

-- On the balanced quartet, the two cherry paths coexist but cannot send a strand to the root.
example : Realizes fork (fun i => i.isSome) false :=
  ⟨false, false, rfl, rfl, ⟨true, true, rfl, rfl, trivial, trivial⟩,
    ⟨true, true, rfl, rfl, trivial, trivial⟩⟩

example : ((polytope cherry).extremePoints ℝ).ncard = 2 :=
  ncard_extremePoints_polytope cherry

example : ((polytope (.node () cherry .nil)).extremePoints ℝ).ncard = 3 :=
  ncard_extremePoints_polytope _

example : ((polytope fork).extremePoints ℝ).ncard = 5 := ncard_extremePoints_polytope _

-- The balanced quartet gives a quadratic relation by independently choosing its two cherries.
private def quartetColumn (a b : Bool) : {x // Realizes fork x false} :=
  ⟨fun i => match i with
    | none => false
    | some (.inl _) => a
    | some (.inr _) => b,
   ⟨false, false, rfl, rfl,
    ⟨a, a, by cases a <;> rfl, by cases a <;> rfl, trivial, trivial⟩,
    ⟨b, b, by cases b <;> rfl, by cases b <;> rfl, trivial, trivial⟩⟩⟩

example : MvPolynomial.X (quartetColumn false false) * MvPolynomial.X (quartetColumn true true) -
    MvPolynomial.X (quartetColumn true false) * MvPolynomial.X (quartetColumn false true) ∈
      ideal ℚ fork := by
  apply (quadratic_mem_ideal_iff ℚ fork _ _ _ _).2
  ext ⟨v, b⟩
  rcases v with _ | (i | i) <;> cases b <;> rfl

-- A five-leaf example: the centre is unmarked and its three internal neighbours are marked.
-- It respects all adjacent pair bounds but violates the one-node cluster inequality.
example {z : Internal (node () fork nil) → ℝ} (h₀ : z none = 1)
    (h₁ : z (some (.inl none)) = 0) (h₂ : z (some (.inl (some (.inl none)))) = 1)
    (h₃ : z (some (.inl (some (.inr none)))) = 1) : z ∉ polytope (node () fork nil) := by
  intro hz
  have h := (root_frontier_bounds fork nil hz).1 (.join (.stop nil nil) (.stop nil nil))
  simp only [Frontier.width, Nat.cast_add, Nat.cast_one] at h
  change z none + (2 * z (some (.inl none)) + z (some (.inl (some (.inl none)))) +
    z (some (.inl (some (.inr none))))) ≤ (1 + 1 : ℝ) at h
  rw [h₀, h₁, h₂, h₃] at h
  norm_num at h

end CFNMolecularClockTest
