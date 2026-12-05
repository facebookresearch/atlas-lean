/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleMindedRepresentation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-! # Exercises: succinct requests and explicit bundle entries -/

open MathlibExt.GameTheory.MechanismDesign.SingleMinded

/-- Three goods have eight table entries, seven of which are nonempty. -/
example : Fintype.card (Finset (Fin 3)) = 8 ∧
    ((Finset.univ : Finset (Finset (Fin 3))).erase ∅).card = 7 := by decide

/-- The nonzero entries for the request `{0,2}` include both it and its proper superset. -/
example : value ({0, 2} : Finset (Fin 3)) 9 {0, 2} = 9 ∧
    value ({0, 2} : Finset (Fin 3)) 9 {0, 1, 2} = 9 ∧
    value ({0, 2} : Finset (Fin 3)) 9 {0} = 0 :=
  ⟨value_of_subset (by decide), value_of_subset (by decide), value_of_not_subset (by decide)⟩

/-- The tables of two different requests can coincide at zero, but not at nine. -/
example : value ({0, 2} : Finset (Fin 3)) 0 = value {0} 0 ∧
    value ({0, 2} : Finset (Fin 3)) 9 ≠ value {0} 9 := by
  constructor
  · exact (value_eq_value_iff _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩)
  · rw [ne_eq, value_eq_value_iff]
    norm_num [show ({0, 2} : Finset (Fin 3)) ≠ {0} by decide]
