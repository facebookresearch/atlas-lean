/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ThomasonHamiltonParity

namespace ThomasonHamiltonParityTest
open SimpleGraph Thomason Finset

private abbrev complete4 := (⊤ : SimpleGraph (Fin 4))
private abbrev four : List (Fin 4) := [0, 1, 2, 3]
private abbrev leftTour := edges ([0, 1, 2, 3, 0] : List (Fin 4))
private abbrev rightTour := edges ([0, 1, 3, 2, 0] : List (Fin 4))
private abbrev thirdTour := edges ([0, 2, 1, 3, 0] : List (Fin 4))

-- The answer consists of two distinct *undirected* edge sets, even when the
-- marked orientation is reversed. The third Hamilton cycle avoids this edge.
example : enumerate complete4 four 0 1 = {leftTour, rightTour} ∧
    enumerate complete4 four 1 0 = {leftTour, rightTour} ∧
    leftTour ≠ rightTour ∧ thirdTour ∉ enumerate complete4 four 0 1 := by decide +kernel
example : Through complete4 0 1 leftTour ∧ Through complete4 0 1 rightTour := by
  rw [← mem_enumerate four (by decide) (by decide), ← mem_enumerate four (by decide) (by decide)]
  decide +kernel
private def path₁ : State complete4 0 1 := ⟨([1, 2], 3), by unfold Valid; decide +kernel⟩
private def path₂ : State complete4 0 1 := ⟨([1, 3], 2), by unfold Valid; decide +kernel⟩
example : Pivot path₁ path₂ 1 ∧ Pivot path₂ path₁ 1 := by
  constructor <;> exact ⟨by decide, [], [], rfl, rfl⟩
example : (rotations complete4 0 1).Adj path₁ path₂ :=
  (rotations_adj ..).mpr ⟨1, by exact ⟨by decide, [], [], rfl, rfl⟩⟩
example : ((rotations complete4 0 1).neighborSet path₁).ncard = 1 := by
  have d := rotation_degree path₁
  change _ + 1 + (if complete4.Adj 3 0 then 1 else 0) = complete4.degree 3 at d
  rw [show complete4.degree 3 = 3 by decide +kernel] at d
  simp only [show complete4.Adj 3 0 by decide, ite_true] at d; omega

-- The square is Hamiltonian but its unique edge set through 0--1 is a
-- counterexample if the odd-degree condition is omitted.
example : enumerate (cycleGraph 4) four 0 1 = {leftTour} := by decide +kernel
example : ¬Even (enumerate (cycleGraph 4) four 0 1).card := by decide +kernel
example : enumerate (⊤ : SimpleGraph (Fin 2)) [0, 1] 0 1 = ∅ := by decide +kernel

-- K₃,₃ has four undirected cycles through a particular edge. A pair on the
-- same side belongs to no cycle as an edge, even though there are spanning paths.
private abbrev V := Fin 3 × Bool
private def bip : SimpleGraph V where
  Adj x y := x.2 ≠ y.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩
private instance : DecidableRel bip.Adj := fun x y => inferInstanceAs (Decidable (x.2 ≠ y.2))
private abbrev six : List V := [(0, false), (1, false), (2, false), (0, true), (1, true), (2, true)]
example : (enumerate bip six (0, false) (0, true)).card = 4 ∧
    (enumerate bip six (0, false) (1, false)).card = 0 := by decide +kernel

end ThomasonHamiltonParityTest
