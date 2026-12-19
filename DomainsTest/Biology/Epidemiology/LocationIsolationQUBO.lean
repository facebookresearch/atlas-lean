/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LocationIsolationQUBO
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the QUBO formulation of location isolation

Two locations: the threshold of the invariance proposition, and the QUBO coefficients and costs
on a concrete network.
-/

open Domains.Biology.Epidemiology.LocationIsolationQUBO

namespace DomainsTest.Biology.Epidemiology.LocationIsolationQUBO

/-- The sizes `1` and `100`, with infection from the second location into the first. -/
private def n₂ : Fin 2 → ℝ := ![1, 100]

private def A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]

/-- The state `(0, 100)` lies in the box. -/
example : (![0, 100] : Fin 2 → ℝ) ∈ box n₂ := by
  intro i
  fin_cases i <;> simp [n₂]

/-- With the infection rate `1`, the bound with a maximum over the locations holds: the second
location has the threshold `1`. -/
example : ∃ i, (1 : ℝ) ≤ (1 + ∑ j, A₂ i j * n₂ j / n₂ i)⁻¹ := by
  refine ⟨1, ?_⟩
  simp [A₂, n₂, Fin.sum_univ_two]

/-- The bound for every location fails: the first location has the threshold `1 / 101`. -/
example : ¬ ∀ i, (1 : ℝ) ≤ (1 + ∑ j, A₂ i j * n₂ j / n₂ i)⁻¹ := by
  intro h
  have := h 0
  simp [A₂, n₂, Fin.sum_univ_two] at this
  norm_num at this

/-- Hence the box is not invariant for the infection rate `1`: the state `(0, 100)` is sent to
`(100, 100)`, which leaves the box. -/
example : step n₂ A₂ 0 1 (fun _ => 0) ![0, 100] ∉ box n₂ := by
  intro h
  have := (h 0).2
  simp [step, infectionForce, n₂, A₂, Fin.sum_univ_two] at this

/-- The network of two locations of size `10`, with `2` infected each and unit mobility. -/
private def n₁₀ : Fin 2 → ℝ := ![10, 10]

private def A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

/-- The linear coefficients are `-1.91`. -/
example : linearCoeff n₁₀ A₁ (1 / 2) (1 / 2) (2 / 5) ![2, 2] 0 = -191 / 100 := by
  simp [linearCoeff, isolatedInfected, susceptibleFraction, importedForce, n₁₀, A₁,
    Fin.sum_univ_two]
  norm_num

/-- The quadratic coefficients are `0.296`. -/
example : quadCoeff n₁₀ A₁ (1 / 2) (1 / 2) ![2, 2] 0 1 = 37 / 125 := by
  simp [quadCoeff, n₁₀, A₁, Fin.sum_univ_two]
  norm_num

/-- Keeping both locations open costs `11.648` over two steps with `γ = 2 / 5`. -/
example : cost n₁₀ A₁ (1 / 2) (1 / 2) (2 / 5) 2 ![2, 2] 0 = 1456 / 125 := by
  simp [cost, Finset.sum_range_succ, Function.iterate_succ, step, infectionForce, n₁₀, A₁,
    Fin.sum_univ_two]
  norm_num

/-- Isolating both locations costs `14.876`. -/
example : cost n₁₀ A₁ (1 / 2) (1 / 2) (2 / 5) 2 ![2, 2] 1 = 3719 / 250 := by
  simp [cost, Finset.sum_range_succ, Function.iterate_succ, step, infectionForce, n₁₀, A₁,
    Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.Epidemiology.LocationIsolationQUBO
