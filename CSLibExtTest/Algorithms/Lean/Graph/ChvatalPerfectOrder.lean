/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ChvatalPerfectOrder
import Mathlib.Data.Fin.VecNotation

namespace ChvatalPerfectOrderTest
open Finset SimpleGraph SimpleGraph.ChvatalPerfectOrder
open MetaMathlibExt.Complexity.NPComplete.PerfectlyOrderableGraph

-- A triangle on 1,2,3 with the additional edge 0--2. The earliest color-0
-- neighbor of 2 is 0, but only 1 is also adjacent to 3. The recovered clique
-- must use 1 and not 0; the additional 1--2 edge prevents an induced obstruction.
private def edges₄ : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 2), (1, 3), (2, 3)}
private def paw := SimpleGraph.fromRel (fun x y => (x, y) ∈ edges₄)
private instance : DecidableRel paw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ edges₄ ∨ (y, x) ∈ edges₄)))
example : checkOrder paw Fin.val = true := by decide +kernel
example : List.ofFn (greedy paw Fin.val univ) = [0, 0, 1, 2] := by decide +kernel
example : choices paw univ (greedy paw Fin.val univ) 0 {2, 3} = {1} := by decide +kernel
example : witnessClique paw Fin.val univ = {1, 2, 3} := by decide +kernel
example : colorCount paw Fin.val ∅ = 0 ∧ witnessClique paw Fin.val ∅ = ∅ := by decide +kernel
example : badPaths paw (fun _ => 0) = ∅ ∧ checkOrder paw (fun _ => 0) = false := by decide +kernel
example : (paw.induce (↑(univ : Finset (Fin 4)) : Set (Fin 4))).cliqueNum = 3 := by
  have h : IsPerfectOrder paw Fin.val := badPaths_empty.mp (by decide +kernel)
  exact (maximum_clique Fin.val_injective h univ).2.trans (by decide +kernel)

-- The bad P₄ is masked on the full graph by a disjoint triangle. Greedy uses
-- three colors both globally and on the path; only the latter is suboptimal.
private def edges₇ : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (4, 6)}
private def masked := SimpleGraph.fromRel (fun x y => (x, y) ∈ edges₇)
private instance : DecidableRel masked.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ edges₇ ∨ (y, x) ∈ edges₇)))
private def badRank : Fin 7 → ℕ := ![0, 2, 3, 1, 4, 5, 6]
private theorem ranks_inj : Function.Injective badRank := by intro x y; revert y x; decide +kernel
private def pathSide : Finset (Fin 7) := {0, 1, 2, 3}
example : badPaths masked badRank = {(0, 1, 2, 3), (3, 2, 1, 0)} := by decide +kernel
example : List.ofFn (greedy masked badRank univ) = [0, 1, 2, 0, 0, 1, 2] := by decide +kernel
example : colorCount masked badRank pathSide = 3 ∧
    (masked.induce (pathSide : Set (Fin 7))).chromaticNumber = 2 :=
  obstruction_gap ranks_inj (show Obstruction masked badRank 0 1 2 3 by
    unfold Obstruction; decide +kernel)
example : (colorCount masked badRank univ : ℕ∞) =
    (masked.induce (↑(univ : Finset (Fin 7)) : Set (Fin 7))).chromaticNumber := by
  have good : IsPerfectOrder masked Fin.val := badPaths_empty.mp (by decide +kernel)
  rw [← optimal_of_no_obstruction Fin.val_injective good univ]
  congr 1
example : checkOrder masked badRank = false := by decide +kernel
example : colorCount masked badRank ({0, 2, 3} : Finset (Fin 7)) = 2 := by decide +kernel

-- With tied ranks the raw run and the clique witness can both have size one,
-- even though the paw contains a triangle. Their matching sizes alone do not certify χ.
example : colorCount paw (fun _ => 0) univ = 1 ∧
    (witnessClique paw (fun _ => 0) univ).card = 1 ∧
    (paw.induce (↑(univ : Finset (Fin 4)) : Set (Fin 4))).chromaticNumber = 3 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have good : IsPerfectOrder paw Fin.val := badPaths_empty.mp (by decide +kernel)
  rw [← optimal_of_no_obstruction Fin.val_injective good univ]
  decide +kernel

-- Climbing retains the seed, including a nonedge if an arbitrary seed contains it.
example : {0, 1} ⊆ climb paw univ (greedy paw Fin.val univ) 2 {0, 1} ∧ ¬paw.Adj 0 1 := by
  decide +kernel

end ChvatalPerfectOrderTest
