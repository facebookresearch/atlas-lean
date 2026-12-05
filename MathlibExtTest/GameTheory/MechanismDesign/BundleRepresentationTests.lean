/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BundleRepresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.NormNum

/-! # Tests for explicit tables and single-minded descriptions -/

namespace MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.Tests

open MathlibExt.GameTheory.MechanismDesign SingleMinded BundleRepresentation

/-- The three-good request `{0, 1}`: its satisfying supersets. -/
example : (Finset.univ.filter fun S : Finset (Fin 3) => {0, 1} ⊆ S) = {{0, 1}, {0, 1, 2}} := by
  decide

/-- At value `5` the table equals `5` exactly on those supersets and `0` elsewhere. -/
example (A : Finset (Fin 3)) : value {0, 1} 5 A = 5 ↔ ({0, 1} : Finset (Fin 3)) ⊆ A := by
  by_cases h : ({0, 1} : Finset (Fin 3)) ⊆ A <;> simp [value, h]

example : value ({0, 1} : Finset (Fin 3)) 5 {0, 1, 2} = 5 := value_of_subset (by decide)
example : value ({0, 1} : Finset (Fin 3)) 5 {0, 2} = 0 := value_of_not_subset (by decide)

/-- The explicit table has `8` entries, `7` of them nonempty, by the theorems and by direct
enumeration. -/
example : Fintype.card (Finset (Fin 3)) = 8 := by simp [Fintype.card_finset]
example : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
example : (Finset.univ.filter fun S : Finset (Fin 3) => S.Nonempty).card = 7 := by
  rw [card_nonempty_bundles]; rfl
example : (Finset.univ.filter fun S : Finset (Fin 3) => S.Nonempty).card = 7 := by decide

/-- The succinct code: three membership bits and the scalar. -/
example : bundleBits ({0, 1} : Finset (Fin 3)) = ![true, true, false] := by decide
example : bitsBundle ![true, true, false] = ({0, 1} : Finset (Fin 3)) := by decide
example : value ({0, 1} : Finset (Fin 3)) 5 =
    fun A => if bitsBundle ![true, true, false] ⊆ A then 5 else 0 := by
  rw [value_eq_ofBits, show bundleBits ({0, 1} : Finset (Fin 3)) = ![true, true, false] by decide]

/-- Two distinct nonzero requests are separated by a test bundle. -/
example : value ({0} : Finset (Fin 3)) 5 {0} ≠ value {0, 1} 5 {0} := by
  rw [value_of_subset le_rfl, value_of_not_subset (by decide)]; norm_num

/-- A negative scalar is returned for an award containing the whole decoded request; merely
meeting that request returns zero. -/
example : value ({0, 1} : Finset (Fin 3)) (-3) {0, 1, 2} = -3 ∧
    value ({0, 1} : Finset (Fin 3)) (-3) {0, 2} = 0 := by
  rw [value_eq_ofBits]
  simp only [bitsBundle_bundleBits]
  exact ⟨ite_eq_left (by decide), ite_eq_right (by decide)⟩

/-- Same bundle, different scalars: separated at the bundle itself. -/
example : value ({0, 1} : Finset (Fin 3)) 5 {0, 1} ≠ value {0, 1} 7 {0, 1} := by
  rw [value_of_subset le_rfl, value_of_subset le_rfl]; norm_num

/-- Zero-value types are the exception: distinct requests, one table. -/
example : value ({0} : Finset (Fin 3)) 0 = value {1, 2} 0 := by
  funext A
  simp [value]

/-- Without a nonzero scalar the "equals the value iff contained" test fails. -/
example : value ({0} : Finset (Fin 3)) 0 {1} = 0 ∧ ¬ ({0} : Finset (Fin 3)) ⊆ {1} :=
  ⟨by simp [value], by decide⟩

/-- With zero goods the only bundle is empty, so the table has one entry and no nonempty row. -/
example : Fintype.card (Finset (Fin 0)) = 1 ∧
    (Finset.univ.filter fun S : Finset (Fin 0) => S.Nonempty).card = 0 := by decide

/-- Even for real scalars, a finite binary code exists with zero goods: there is no nonempty
request to encode. -/
example : ∃ enc : {p : Finset (Fin 0) × ℝ // p.1.Nonempty} → List Bool,
    Function.Injective enc :=
  ⟨fun _ => [], fun x _ _ => Fin.elim0 x.property.choose⟩

/-- Even with one good, allowing infinite bit streams as scalars gives uncountably many reports. -/
example : ¬ Countable {p : Finset (Fin 1) × (ℕ → Bool) // p.1.Nonempty} :=
  not_countable_types_bitStream

example : ¬ ∃ enc : {p : Finset (Fin 2) × (ℕ → Bool) // p.1.Nonempty} → List Bool,
    Function.Injective enc :=
  have : Uncountable (ℕ → Bool) := ⟨not_countable_nat_bool⟩
  not_exists_injective_list_bool

/-- Even one actual good and real scalar values already preclude lossless finite-word encoding. -/
example : ¬ ∃ enc : {p : Finset (Fin 1) × ℝ // p.1.Nonempty} → List Bool,
    Function.Injective enc := not_exists_injective_list_bool

end MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.Tests
