/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CompartmentalHamiltonian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for compartmental models being Hamiltonian

The classic SIR model with infection rate `2` and recovery rate `1` as a concrete instance:
its rates are smooth and conserving, its bracket matrix is Poisson, each compartment brackets
with the total population to its rate, and the fundamental brackets are `{S, I} = 0`,
`{S, R} = -2·S·I` and `{I, R} = 2·S·I - I`.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Proposition 2 and Corollary 1, and Proposition 1
for generalized SIR.
-/

namespace DomainsTest.Biology.CompartmentalHamiltonian

open scoped ContDiff
open Domains.Biology.Epidemiology.CompartmentalHamiltonian
open Domains.Biology.CompartmentalHamiltonian

private def sirRates : (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
  fun y => ![-(2 * y 0 * y 1), 2 * y 0 * y 1 - y 1, y 1]

private theorem sir_smooth : ∀ μ, ContDiff ℝ ∞ (fun y => sirRates y μ) := by
  intro μ
  fin_cases μ <;> simp [sirRates] <;> fun_prop

private theorem sir_cons :
    ∀ y, sirRates y (Fin.last 2) = -∑ i : Fin 2, sirRates y (Fin.castSucc i) := by
  intro y
  have e_last : Fin.last 2 = 2 := rfl
  have e0 : Fin.castSucc (0 : Fin 2) = 0 := rfl
  have e1 : Fin.castSucc (1 : Fin 2) = 1 := rfl
  simp [sirRates, Fin.sum_univ_two, e_last, e0, e1]

private theorem last_eq_two : Fin.last 2 = 2 := rfl

/-- Classic SIR rates form a Poisson system. -/
example : IsPoisson 3 (poissonMatrix 2 sirRates) := by
  obtain ⟨hpois, _⟩ := compartmental_hamiltonian 2 sirRates sir_smooth sir_cons
  exact hpois

/-- The `S` equation: `{S, H} = -2·S·I`. -/
example (x : Fin 3 → ℝ) :
    poissonBracket 3 (poissonMatrix 2 sirRates) (fun y => y 0) (hamiltonian 3) x
      = -(2 * (Fin.init x) 0 * (Fin.init x) 1) := by
  obtain ⟨_, hflow⟩ := compartmental_hamiltonian 2 sirRates sir_smooth sir_cons
  have h := hflow x 0
  simpa [sirRates] using h

/-- The `I` equation: `{I, H} = 2·S·I - I`. -/
example (x : Fin 3 → ℝ) :
    poissonBracket 3 (poissonMatrix 2 sirRates) (fun y => y 1) (hamiltonian 3) x
      = 2 * (Fin.init x) 0 * (Fin.init x) 1 - (Fin.init x) 1 := by
  obtain ⟨_, hflow⟩ := compartmental_hamiltonian 2 sirRates sir_smooth sir_cons
  have h := hflow x 1
  simpa [sirRates] using h

/-- The `R` equation: `{R, H} = I`, where conservation closes the last row. -/
example (x : Fin 3 → ℝ) :
    poissonBracket 3 (poissonMatrix 2 sirRates) (fun y => y (Fin.last 2))
        (hamiltonian 3) x
      = (Fin.init x) 1 := by
  obtain ⟨_, hflow⟩ := compartmental_hamiltonian 2 sirRates sir_smooth sir_cons
  have h := hflow x (Fin.last 2)
  simpa [sirRates, last_eq_two] using h

/-- The `S`-`I` bracket vanishes. -/
example (x : Fin 3 → ℝ) : poissonMatrix 2 sirRates x 0 1 = 0 := by
  simp [poissonMatrix]

/-- The `S`-`R` bracket is the `S` rate. -/
example (x : Fin 3 → ℝ) :
    poissonMatrix 2 sirRates x 0 (Fin.last 2) = -(2 * (Fin.init x) 0 * (Fin.init x) 1) := by
  simp [poissonMatrix, sirRates]

/-- The `I`-`R` bracket is the `I` rate. -/
example (x : Fin 3 → ℝ) :
    poissonMatrix 2 sirRates x 1 (Fin.last 2)
      = 2 * (Fin.init x) 0 * (Fin.init x) 1 - (Fin.init x) 1 := by
  simp [poissonMatrix, sirRates]

end DomainsTest.Biology.CompartmentalHamiltonian
