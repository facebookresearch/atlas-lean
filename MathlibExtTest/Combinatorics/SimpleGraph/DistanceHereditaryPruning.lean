/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DistanceHereditaryPruning

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open Finset SimpleGraph SimpleGraph.DistancePruning

-- The four-vertex path has no twins at the outset. After deleting endpoint 0 the two
-- leaves 1 and 3 become false twins. Trying that same twin deletion too early is invalid.
private abbrev path4 := pathGraph 4
private def order4 : List (Fin 4 × Fin 4) := [(0, 1), (1, 3), (2, 3)]
example : (∀ x y : Fin 4, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧
    ¬(path4.Adj x z ↔ path4.Adj y z)) ∧ check path4 univ order4 = true ∧
    checkStep path4 univ 1 3 = false := by decide +kernel
example : path4.Connected ∧ Hereditary path4 := (pruning_iff _).mp
  ⟨order4, (check_spec path4 univ order4).mp (by decide +kernel)⟩

-- The house contains the induced path 1--2--3--4, but its endpoints have length two
-- through 0. The house and the five-cycle are both connected and the greedy procedure
-- rejects each of them.
private def house : SimpleGraph (Fin 5) := fromRel (fun i j =>
  (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4))
private instance : DecidableRel house.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x = 0 ∧ (y = 1 ∨ y = 3 ∨ y = 4) ∨ x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 3 ∨
    x = 3 ∧ y = 4) ∨ (y = 0 ∧ (x = 1 ∨ x = 3 ∨ x = 4) ∨ y = 1 ∧ x = 2 ∨ y = 2 ∧ x = 3 ∨
    y = 3 ∧ x = 4))))
example : recognize house univ = none ∧ recognize (cycleGraph 5) univ = none := by decide +kernel
example : ¬Hereditary house := by
  intro dh; obtain ⟨l,h⟩ := (recognize_spec house).mpr ⟨by decide +kernel,dh⟩
  rw [show recognize house univ = none by decide +kernel] at h; contradiction

-- A four-cycle uses a false-twin step, whereas the triangle uses true twins. Reject
-- false twins with no common neighbor: this would otherwise generate a disconnected pair.
example : checkStep (cycleGraph 4) univ 0 2 = true ∧
    checkStep (⊤ : SimpleGraph (Fin 3)) univ 0 1 = true ∧
    checkStep (⊥ : SimpleGraph (Fin 2)) univ 0 1 = false := by decide +kernel
example : recognize path4 univ = some [(0, 1), (1, 2), (2, 3)] ∧
    recognize (⊥ : SimpleGraph (Fin 1)) univ = some [] ∧
    recognize (⊥ : SimpleGraph (Fin 0)) univ = none := by decide +kernel
