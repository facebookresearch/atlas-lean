/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorCosts
import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphCost
import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorCorrect

/-! # Tests for the finite three-coloring gadget

The tests cover zero vertices, a nonloop edge, ignored loops, malformed input, invalid
endpoints, and the local one-hot and edge cost conditions. They make no assertion that
the complete polynomial-time SAT reduction has yet been constructed.
-/

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
  Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
  WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
  Cslib.Complexity.Karp

example : (instanceOfGraph 0 []).1 = 1 := rfl
example : (instanceOfGraph 0 []).2.1 = [] := rfl
example : (instanceOfGraph 0 []).2.2 = 0 := rfl
example : (instanceOfGraph 2 [(0, 1)]).1 = 7 := rfl
example : (instanceOfGraph 2 [(0, 1)]).2.1.length = 33 := rfl
example : (instanceOfGraph 2 [(0, 1)]).2.2 = 11 := rfl
example : (instanceOfGraph 1 [(0, 0)]).2.1.length = 12 := rfl
example : (instanceOfGraph 1 [(0, 0)]).2.2 = 4 := rfl
example : reduceMwer [] = [] := rfl
example : reduceMwer (encodeE 1 [(0, 1)]) = [] := by
  rw [reduceMwer, decodeE_encodeE]
  rfl
-- Loops are ignored only after validating their endpoints.
example : reduceMwer (encodeE 1 [(1, 1)]) = [] := by
  rw [reduceMwer, decodeE_encodeE]
  rfl
example : reduceMwer (encodeE 1 [(0, 0)]) = reduceMwer (encodeE 1 []) := by
  rw [reduceMwer, decodeE_encodeE, reduceMwer, decodeE_encodeE]
  rfl
example : mwerDec [] = false := mwerDec_nil

private def selectsFirst : ℕ → Bool := fun k => decide (k = 1)

-- Actual matrix weights retain the multiplicity and sign of their fragment constraints.
example : weight (matrixOf (instanceOfGraph 1 [])) (0 : Fin 4) (1 : Fin 4) = 2 := by decide
example : weight (matrixOf (instanceOfGraph 1 [])) (1 : Fin 4) (2 : Fin 4) = -2 := by decide
example : mwerPhasingCost (matrixOf (instanceOfGraph 1 [])) (fun k => selectsFirst k.val) = 4 := by
  have hw := mwerPhasingCost_constraintMatrix 4 (constraints 1 [])
    (constraints_valid 1 [] (by simp)) selectsFirst
  have hc : (constraintListCost selectsFirst (constraints 1 []) : ℤ) = 4 := by decide
  have he := congrArg (fun M : Fin ((constraints 1 []).map (constraintRow 4)).length →
      Fin 4 → Option Bool => mwerPhasingCost M (fun k => selectsFirst k.val))
    (matrixOf_instanceOfGraph 1 [])
  exact he.trans (hw.trans hc)

example : constraintListCost selectsFirst (vertexConstraints 0) = 4 := by decide
example : IsOneHot selectsFirst 0 := by simp [IsOneHot, IsSelected, selectsFirst, site]
example : constraintListCost (fun _ => false) (vertexConstraints 0) = 6 := by decide
example : ¬ IsOneHot (fun _ => false) 0 := by simp [IsOneHot, IsSelected]
example : constraintListCost (fun _ => false) (edgeConstraints (0, 1)) = 3 := by decide
example : HasDifferentSelectedColors (fun _ => false) 0 1 := by
  simp [HasDifferentSelectedColors, IsSelected]

private def selectsSame : ℕ → Bool := fun k => decide (k = 1 ∨ k = 4)

example : constraintListCost selectsSame (edgeConstraints (0, 1)) = 5 := by decide
example : ¬ HasDifferentSelectedColors selectsSame 0 1 := by
  simp [HasDifferentSelectedColors, IsSelected, selectsSame, site]

private def emptyMatrix : Fin 0 → Fin 3 → Option Bool := fun r => Fin.elim0 r

example : IsMWERFeasible emptyMatrix 0 := by
  classical
  have hG : compassGraph emptyMatrix = ⊥ := by
    ext u v
    constructor
    · rintro ⟨-, r, -⟩
      exact Fin.elim0 r
    · intro h
      cases h
  have hnz : ∀ ⦃u v : Fin 3⦄, (compassGraph emptyMatrix).Adj u v →
      weight emptyMatrix u v ≠ 0 := by
    intro u v h
    rw [hG] at h
    cases h
  apply (isMWERFeasible_iff_exists_phasingCost emptyMatrix hnz 0).mpr
  refine ⟨fun _ => false, ?_⟩
  have he : (compassGraph emptyMatrix).edgeFinset = ∅ :=
    SimpleGraph.edgeFinset_eq_empty.mpr hG
  simp [mwerPhasingCost, mwerBadEdges, he]
