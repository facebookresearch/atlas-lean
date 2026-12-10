/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.GaleTransportation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Gale's feasibility condition

* Two sources with supplies `2, 1`, two destinations with demands `1, 2` and the allowed pairs
  `(0, 0)`, `(0, 1)`, `(1, 1)`: the shipment `x = ((1, 1), (0, 1))` exists, so Gale's condition
  holds, and the theorem gives an integral shipment.
* One source and one destination, supply and demand `1`, no allowed pair: Gale's condition fails
  for the destination, so no shipment exists, although the data are integral.
* Two sources and two destinations with supplies and demands `1`, every pair allowed, and the
  costs `0` on the pairs `(0, 0)` and `(1, 1)` and `1` on the others: the theorem gives an integral
  shipment of least cost, whose cost is `0`.
-/

namespace MathlibExtTest.Combinatorics.Graph.GaleTransportation

open MathlibExt.Combinatorics.Graph.Transportation Finset

/-! ### A feasible problem -/

private def E₁ : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 1)}

private def a₁ : Fin 2 → ℝ := ![2, 1]

private def d₁ : Fin 2 → ℝ := ![1, 2]

private def x₁ : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 1]]

private theorem isShipment_x₁ : IsShipment E₁ a₁ d₁ x₁ := by
  refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [x₁]
  · fin_cases i <;> fin_cases j <;> simp_all [E₁, x₁]
  · fin_cases i <;> norm_num [x₁, a₁, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [x₁, d₁, Fin.sum_univ_two]

private theorem a₁_nonneg (i : Fin 2) : 0 ≤ a₁ i := by
  fin_cases i <;> norm_num [a₁]

private theorem d₁_nonneg (j : Fin 2) : 0 ≤ d₁ j := by
  fin_cases j <;> norm_num [d₁]

private theorem sum_a₁ : ∑ i, a₁ i = ∑ j, d₁ j := by
  norm_num [a₁, d₁, Fin.sum_univ_two]

-- Gale's condition holds, as a shipment exists.
example (D : Finset (Fin 2)) : ∑ j ∈ D, d₁ j ≤ ∑ i ∈ neighbors E₁ D, a₁ i :=
  (gale_transportation E₁ a₁ d₁ a₁_nonneg d₁_nonneg sum_a₁).1.1 ⟨x₁, isShipment_x₁⟩ D

-- With the integral data, there is an integral shipment.
example : ∃ z : Fin 2 → Fin 2 → ℤ, IsShipment E₁ a₁ d₁ fun i j => (z i j : ℝ) := by
  have h := gale_transportation E₁ a₁ d₁ a₁_nonneg d₁_nonneg sum_a₁
  refine (h.2 (h.1.1 ⟨x₁, isShipment_x₁⟩) (fun i => ?_) (fun j => ?_)).1
  · fin_cases i
    · exact ⟨2, by norm_num [a₁]⟩
    · exact ⟨1, by norm_num [a₁]⟩
  · fin_cases j
    · exact ⟨1, by norm_num [d₁]⟩
    · exact ⟨2, by norm_num [d₁]⟩

/-! ### Integral data that are infeasible -/

-- No allowed pair: the demand `1` of the destination exceeds the supply `0` of its neighbours.
example : ¬ ∃ x, IsShipment (∅ : Finset (Fin 1 × Fin 1)) (fun _ => 1) (fun _ => 1) x := by
  rw [(gale_transportation ∅ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by simp)).1]
  intro h
  have := h univ
  simp [neighbors] at this
  linarith

/-! ### A shipment of least cost -/

private def E₂ : Finset (Fin 2 × Fin 2) := univ

private def one₂ : Fin 2 → ℝ := fun _ => 1

private def c₂ : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

private def diag₂ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private theorem isShipment_diag₂ : IsShipment E₂ one₂ one₂ diag₂ := by
  refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [diag₂]
  · simp [E₂] at h
  · fin_cases i <;> norm_num [diag₂, one₂, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [diag₂, one₂, Fin.sum_univ_two]

-- The integral shipment of least cost given by the theorem has cost `0`.
example : ∃ z : Fin 2 → Fin 2 → ℤ, IsShipment E₂ one₂ one₂ (fun i j => (z i j : ℝ)) ∧
    ∑ i, ∑ j, c₂ i j * (z i j : ℝ) = 0 := by
  have h := gale_transportation E₂ one₂ one₂ (fun _ => zero_le_one) (fun _ => zero_le_one) rfl
  obtain ⟨z, hz, hmin⟩ := (h.2 (h.1.1 ⟨diag₂, isShipment_diag₂⟩) (fun _ => ⟨1, by simp [one₂]⟩)
    (fun _ => ⟨1, by simp [one₂]⟩)).2 c₂
  refine ⟨z, hz, le_antisymm ?_ ?_⟩
  · have := hmin diag₂ isShipment_diag₂
    simpa [c₂, diag₂, Fin.sum_univ_two] using this
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
      (by fin_cases i <;> fin_cases j <;> norm_num [c₂]) (hz.1 i j)

end MathlibExtTest.Combinatorics.Graph.GaleTransportation
