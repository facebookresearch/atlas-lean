/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.SplitHorizonPoisonReverse
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for split horizon and poison reverse

Check hand-computed transitions after each failure using the pointwise characterization of a
round. On the triangle the two choices at round three send the finite estimate around the cycle
in opposite directions. The client example uses the theorem on an explicit infinite path run.
-/

namespace Cslib.Algorithms.Networking.DistanceVector.Tests

open SimpleGraph

private abbrev path : SimpleGraph (Fin 3) := (pathGraph 3).deleteEdges {s(1, 2)}

private def pathCost : Fin 3 → Fin 3 → ℕ := ![![0, 1, 0], ![1, 0, 2], ![0, 2, 0]]

private def pathD : ℕ → Fin 3 → ℕ∞
  | 0 => ![3, 2, 0]
  | 1 => ![3, ⊤, 0]
  | _ + 2 => ![⊤, ⊤, 0]

private def pathHop : ℕ → Fin 3 → Option (Fin 3)
  | 0 => ![some 1, some 2, none]
  | 1 => ![some 1, none, none]
  | _ + 2 => ![none, none, none]

-- The old estimate at A is masked to B, but B's old estimate still reaches A.
private theorem path_round_one :
    IsSplitHorizonStep path pathCost 2 (pathD 0) (pathHop 0) (pathD 1) (pathHop 1) := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp [pathGraph_adj, pathCost, pathD, pathHop] <;> decide

-- B now advertises infinity to A, and A still masks its estimate to B.
private theorem path_round_two :
    IsSplitHorizonStep path pathCost 2 (pathD 1) (pathHop 1) (pathD 2) (pathHop 2) := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp [pathGraph_adj, pathCost, pathD, pathHop] <;> decide
private theorem path_stays_unreachable :
    IsSplitHorizonStep path pathCost 2 (pathD 2) (pathHop 2) (pathD 3) (pathHop 3) := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp [pathGraph_adj, pathCost, pathD, pathHop] <;> decide
-- Client: both A and B are still unreachable in round six of this explicit run.
example : pathD 6 0 = ⊤ ∧ pathD 6 1 = ⊤ := by
  have run (k : ℕ) : IsSplitHorizonStep path pathCost 2 (pathD k) (pathHop k)
      (pathD (k + 1)) (pathHop (k + 1)) := by
    rcases k with _ | (_ | k)
    · exact path_round_one
    · exact path_round_two
    · exact path_stays_unreachable
  exact (split_horizon_poison_reverse.1 pathCost rfl rfl rfl pathD pathHop
    rfl rfl rfl rfl run).2 6 (by decide)

private abbrev triangle : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0)}

private def triangleD₀ : Fin 4 → ℕ∞ := ![1, 2, 2, 0]
private def triangleHop₀ : Fin 4 → Option (Fin 4) := ![some 3, some 0, some 0, none]
private def triangleD₁ : Fin 4 → ℕ∞ := ![⊤, 2, 2, 0]
private def triangleHop₁ : Fin 4 → Option (Fin 4) := ![none, some 0, some 0, none]
private def triangleD₂ : Fin 4 → ℕ∞ := ![⊤, 3, 3, 0]
private def triangleHop₂ : Fin 4 → Option (Fin 4) := ![none, some 2, some 1, none]
private def triangleD₃ : Fin 4 → ℕ∞ := ![4, ⊤, ⊤, 0]
private def triangleHop₃B : Fin 4 → Option (Fin 4) := ![some 1, none, none, none]
private def triangleHop₃C : Fin 4 → Option (Fin 4) := ![some 2, none, none, none]

-- A immediately loses its route, but in round one B and C still use A's old advertisement.
example : IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₀ triangleHop₀
    triangleD₁ triangleHop₁ := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp [triangleD₀, triangleHop₀, triangleD₁, triangleHop₁, fromEdgeSet] <;>
    decide

-- A stays unreachable while B and C each take the other's old estimate, at cost 3.
example : IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₁ triangleHop₁
    triangleD₂ triangleHop₂ := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp [triangleD₁, triangleHop₁, triangleD₂, triangleHop₂, fromEdgeSet] <;>
    decide

-- Both B and C offer 4 to A in round three, so either can be selected.
example : IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₂ triangleHop₂
    triangleD₃ triangleHop₃B ∧
    IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₂ triangleHop₂
      triangleD₃ triangleHop₃C := by
  constructor <;> apply isSplitHorizonStep_iff.mpr <;> dsimp only <;> intro x <;> fin_cases x <;>
    simp [triangleD₂, triangleHop₂, triangleD₃, triangleHop₃B, triangleHop₃C, fromEdgeSet] <;>
    decide

-- If A selects B, only C can use A's advertisement in round four; vice versa if A selects C.
example : IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₃ triangleHop₃B
    ![⊤, ⊤, 5, 0] ![none, none, some 0, none] ∧
    IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₃ triangleHop₃C
      ![⊤, 5, ⊤, 0] ![none, some 0, none, none] := by
  constructor <;> apply isSplitHorizonStep_iff.mpr <;> dsimp only <;> intro x <;> fin_cases x <;>
    simp [triangleD₃, triangleHop₃B, triangleHop₃C, fromEdgeSet] <;>
    decide

-- The finite estimate moves to the third vertex again in round five, in either direction.
example : IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 ![⊤, ⊤, 5, 0] ![none, none, some 0, none]
    ![⊤, 6, ⊤, 0] ![none, some 2, none, none] ∧
    IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 ![⊤, 5, ⊤, 0] ![none, some 0, none, none]
      ![⊤, ⊤, 6, 0] ![none, none, some 1, none] := by
  constructor <;> apply isSplitHorizonStep_iff.mpr <;> dsimp only <;> intro x <;> fin_cases x <;> simp [fromEdgeSet] <;>
    decide

-- An adjacent hop is not sufficient: routing B through C with cost 3 in the first round is invalid.
example : ¬IsSplitHorizonStep triangle (fun _ _ ↦ 1) 3 triangleD₀ triangleHop₀
    ![⊤, 3, 2, 0] ![none, some 2, some 0, none] := by
  intro h
  have hB := isSplitHorizonStep_iff.mp h 1
  simp [triangleD₀, triangleHop₀, fromEdgeSet] at hB
  exact (by decide : ¬ (3 : ℕ∞) ≤ 1 + 1) hB.2.1

-- With no links, the off-destination estimate becomes infinite and the destination resets to zero.
example : IsSplitHorizonStep (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 7) 1
    ![0, 42] ![none, none] ![⊤, 0] ![none, none] := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp

-- The destination's zero is not masked; the cost is the receiver-to-sender cost, here 7 not 9.
example : IsSplitHorizonStep (⊤ : SimpleGraph (Fin 2)) (fun x _ ↦ if x = 0 then 7 else 9) 1
    ![⊤, 0] ![none, none] ![7, 0] ![some 1, none] := by
  apply isSplitHorizonStep_iff.mpr
  dsimp only
  intro x
  fin_cases x <;> simp

end Cslib.Algorithms.Networking.DistanceVector.Tests
