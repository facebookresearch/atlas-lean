/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CompartmentalHamiltonian
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

open Domains.Biology.Epidemiology.CompartmentalHamiltonian

namespace DomainsTest.Biology.Epidemiology.CompartmentalHamiltonian

/-- The distinguished compartment has a zero bracket with itself. -/
example (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (x : Fin (n + 1) → ℝ) :
    poissonMatrix n f x (Fin.last n) (Fin.last n) = 0 := by
  simp [poissonMatrix]

/-- The bracket of a nondistinguished compartment with the distinguished one is its rate. -/
example (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (x : Fin (n + 1) → ℝ) (μ : Fin n) :
    poissonMatrix n f x μ.castSucc (Fin.last n) = f (Fin.init x) μ.castSucc := by
  simp [poissonMatrix, Fin.castSucc_ne_last]

/-- The total population of two compartments holding `1` and `2` is `3`. -/
example : hamiltonian 2 ![1, 2] = 3 := by
  norm_num [hamiltonian, Fin.sum_univ_two]

/-- The zero bracket matrix is Poisson. -/
example (M : ℕ) : IsPoisson M (fun _ _ _ => 0) := by
  simp [IsPoisson]

/-- The zero bracket matrix induces the zero bracket of observables. -/
example (M : ℕ) (g h : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) :
    poissonBracket M (fun _ _ _ => 0) g h x = 0 := by
  simp [poissonBracket]

/-- A constant skew-symmetric bracket on two compartments is Poisson: its partial derivatives
vanish, so the Jacobi sums are zero. -/
example : IsPoisson 2 (fun _ μ ν => if μ = ν then 0 else if μ = 0 then 1 else -1) := by
  refine ⟨fun x μ ν => by fin_cases μ <;> fin_cases ν <;> simp, fun x μ ν ρ => ?_⟩
  simp [MetaMathlibExt.partialDeriv]

end DomainsTest.Biology.Epidemiology.CompartmentalHamiltonian
