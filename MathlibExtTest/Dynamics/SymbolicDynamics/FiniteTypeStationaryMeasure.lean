/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.FiniteTypeStationaryMeasure

open MeasureTheory Set SymbolicDynamics.FullShift MathlibExt.Dynamics.SymbolicDynamics

namespace MathlibExtTest.Dynamics.SymbolicDynamics.FiniteTypeStationaryMeasure

/-! ### The definition, over an arbitrary group of translations -/

-- On the window `{0, 1}` of `ℤ`, allow the patterns whose two letters differ.
private def differ : Set (({0, 1} : Finset ℤ) → Bool) :=
  {p | p ⟨0, by simp⟩ ≠ p ⟨1, by simp⟩}

-- The alternating sequence `v ↦ (v is even)` lies in the subshift of finite type of `differ`.
example : (fun v : ℤ => decide (Even v)) ∈ finiteTypeSubshift ({0, 1} : Finset ℤ) differ := by
  intro v
  simp [differ, ← Int.not_even_iff_odd]

-- A constant sequence does not.
example : (fun _ : ℤ => true) ∉ finiteTypeSubshift ({0, 1} : Finset ℤ) differ := by
  intro h
  simpa [differ] using h 0

-- Allowing every pattern gives the full shift.
example {G A : Type*} [Add G] (U : Finset G) :
    finiteTypeSubshift U (univ : Set (U → A)) = univ := by
  ext x
  simp [finiteTypeSubshift]

-- Allowing no pattern gives the empty subshift, even on the empty window.
example {G A : Type*} [AddZeroClass G] (U : Finset G) :
    finiteTypeSubshift U (∅ : Set (U → A)) = ∅ := by
  ext x
  simp [finiteTypeSubshift]

/-! ### Invariant measures on `ℤ^D` -/

-- The window `{0, e₀}` of `ℤ^1`, where `e₀` is the unit vector.
private def window : Finset (Fin 1 → ℤ) := {0, fun _ => 1}

private theorem zero_mem_window : (0 : Fin 1 → ℤ) ∈ window := by simp [window]

private theorem one_mem_window : (fun _ => 1 : Fin 1 → ℤ) ∈ window := by simp [window]

-- The patterns on `{0, e₀}` whose two letters differ.
private def differ₁ : Set (window → Bool) :=
  {p | p ⟨0, zero_mem_window⟩ ≠ p ⟨fun _ => 1, one_mem_window⟩}

-- The alternating configuration lies in the subshift of finite type of `differ₁`.
private theorem alternating_mem :
    (fun v : Fin 1 → ℤ => decide (Even (v 0))) ∈ finiteTypeSubshift window differ₁ := by
  intro v
  simp [differ₁, ← Int.not_even_iff_odd]

-- So the alternating subshift carries a translation-invariant probability measure of mass one.
example : ∃ μ : Measure ((Fin 1 → ℤ) → Bool), IsProbabilityMeasure μ ∧
    (∀ v, MeasurePreserving (shift v) μ μ) ∧ μ (finiteTypeSubshift window differ₁) = 1 :=
  exists_measurePreserving_shift_probabilityMeasure window differ₁ ⟨_, alternating_mem⟩

-- The lattice `ℤ^0` is allowed: there every translation is the identity.
example : ∃ μ : Measure ((Fin 0 → ℤ) → Bool), IsProbabilityMeasure μ ∧
    (∀ v, MeasurePreserving (shift v) μ μ) ∧
      μ (finiteTypeSubshift (∅ : Finset (Fin 0 → ℤ)) univ) = 1 :=
  exists_measurePreserving_shift_probabilityMeasure ∅ univ ⟨fun _ => true, fun _ => mem_univ _⟩

-- The translates of a point of a subshift of finite type stay in it.
example (x : (Fin 1 → ℤ) → Bool) (hx : x ∈ finiteTypeSubshift window differ₁) (w : Fin 1 → ℤ) :
    shift w x ∈ finiteTypeSubshift window differ₁ :=
  mapsTo_shift_finiteTypeSubshift window differ₁ w hx

end MathlibExtTest.Dynamics.SymbolicDynamics.FiniteTypeStationaryMeasure
