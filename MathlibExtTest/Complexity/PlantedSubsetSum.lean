/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.PlantedSubsetSum

open Finset ComplexityTheory.PlantedSum

private def weights : Fin 3 → Fin 7 := ![0, 1, 2]
#guard (planted weights ({0, 1} : Finset (Fin 3))).2 = 3
#guard planted weights ({0, 1} : Finset (Fin 3)) = planted weights {2}
#guard (planted weights ∅).2 = 0

-- Three copies of the largest three-bit weight require five bits in the target sum field.
private def large : Fin 3 → Fin 7 := fun _ ↦ 6
#guard (planted large univ).2 = 21
#guard (BitVec.ofNat 3 (planted large univ).2).toNat = 5
#guard (BitVec.ofNat 5 (planted large univ).2).toNat = 21

-- For weights in {1,2,3}, the singleton mask {0} is ambiguous only on equal-weight pairs.
private def bad := (univ : Finset (Fin 2 → Fin 3)).filter fun a ↦
  ∃ T : Finset (Fin 2), T ≠ {0} ∧ planted a T = planted a {0}
#guard bad.card = 3
#guard (univ : Finset (Fin 2 → Fin 3)).card = 9

example : bad.card ≤ (2 ^ 2 - 1) * 3 ^ (2 - 1) := ambiguous_count (Q := 3) ({0} : Finset (Fin 2))

example (a : Fin 3 → Fin 7) (S : Finset (Fin 3)) :
    (BitVec.ofNat (Nat.clog 2 (3 * 7 + 1)) (planted a S).2).toNat = (planted a S).2 :=
  (exact_width a S).1

#guard ((univ : Finset ((Fin 2 → Fin 3) × Finset (Fin 2))).filter (fun z ↦
  planted z.1 z.2 = (fun _ ↦ (1 : Fin 3), 2))).card = 2

example (b : Fin 2 → Fin 3) (y : ℕ) :
    (univ.filter (fun z : (Fin 2 → Fin 3) × Finset (Fin 2) ↦ planted z.1 z.2 = (b,y))).card =
      (univ.filter (fun S ↦ (planted b S).2 = y)).card := (planted_fibers b y).1
