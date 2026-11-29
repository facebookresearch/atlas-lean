/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoColonizationSIS
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the N-strain SIS model

The one-strain cases keep the double acquisition compartment. One solution checks nonzero
aggregate derivatives at time zero; another starts on the endemic aggregate slice away from `I*`.
-/

open scoped BigOperators

namespace DomainsTest.Biology.Epidemiology.CoColonizationSIS

open Domains.Biology.Epidemiology.CoColonizationSIS

/-- With no transmission and `m = 1`, the initially colonized half clears exponentially. -/
private theorem clearance_solution :
    IsSolution (N := 1) 0 (3 / 4) (1 / 4) (fun _ _ => 1)
      (fun t => 1 - Real.exp (-t) / 2) (fun t _ => Real.exp (-t) / 4)
      (fun t _ _ => Real.exp (-t) / 4) where
  hasDerivAt_susceptible t _ := by
    refine (((hasDerivAt_neg t).exp.div_const 2).const_sub 1).congr_deriv ?_
    norm_num; ring
  hasDerivAt_single t _ _ := by
    refine ((hasDerivAt_neg t).exp.div_const 4).congr_deriv ?_
    norm_num; ring
  hasDerivAt_double t _ _ _ := by
    refine ((hasDerivAt_neg t).exp.div_const 4).congr_deriv ?_
    norm_num; ring

/-- At time zero the two aggregate derivatives are opposite and nonzero. -/
example : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t) / 2) (1 / 2) 0 ∧
    HasDerivAt (colonized (N := 1) (fun t _ => Real.exp (-t) / 4)
      (fun t _ _ => Real.exp (-t) / 4)) (-1 / 2) 0 := by
  have h := clearance_solution.hasDerivAt_aggregate (t := 0) le_rfl
  norm_num [colonized, Fin.sum_univ_one] at h ⊢
  exact h

/-- The computed endemic state for `β = 2` and `m = 1` has `S* = T* = 1/2`. -/
example : 0 < (1 / 2 : ℝ) ∧ 1 * (1 - 1 / 2) - 2 * (1 / 2) * (1 / 2) = (0 : ℝ) ∧
    (2 : ℝ) * (1 / 2) * (1 / 2) - 1 * (1 / 2) = 0 := by
  convert endemic_equilibrium (β := 2) (γ := 3 / 4) (d := 1 / 4)
    (by norm_num) (by norm_num) using 1 <;> norm_num

/-- At `β = 2` and `m = 1`, the only stationary aggregate state with `T ≠ 0` is `(1/2, 1/2)`. -/
example {s T : ℝ} (hT : T ≠ 0) :
    ((1 - s) - 2 * s * T = 0 ∧ 2 * s * T - T = 0) ↔ s = 1 / 2 ∧ T = 1 / 2 := by
  have h := endemic_equilibrium_iff (β := 2) (γ := 3 / 4) (d := 1 / 4)
    (by norm_num) (by norm_num) (s := s) hT
  norm_num at h ⊢
  exact h

/-- With neutral `k = 1` and `T* = 1/2`, the equilibrium single prevalence is `1/4`. -/
example : (1 : ℝ) * (1 / 2) / (1 + 2 * 1 * (1 / 2)) = 1 / 4 := by norm_num

/-- A solution with constant endemic aggregates and initially no double colonization. -/
private theorem neutral_transient :
    IsSolution (N := 1) 2 (3 / 4) (1 / 4) (fun _ _ => 1) (fun _ => 1 / 2)
      (fun t _ => (1 + Real.exp (-2 * t)) / 4) (fun t _ _ => (1 - Real.exp (-2 * t)) / 4) := by
  refine ⟨fun t _ => (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv ?_, ?_, ?_⟩
  · simp only [carriage, Fin.sum_univ_one]
    ring
  · intro t _ _
    have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
    refine ((he.const_add 1).div_const 4).congr_deriv ?_
    simp only [carriage, Fin.sum_univ_one]
    ring
  · intro t _ _ _
    have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
    refine ((he.const_sub 1).div_const 4).congr_deriv ?_
    simp only [carriage, Fin.sum_univ_one]
    ring

/-- The transient meets the fixed-aggregate hypothesis at every nonnegative time. -/
example (t : ℝ) (ht : 0 ≤ t) : (1 + Real.exp (-2 * t)) / 4 =
    1 / 4 + Real.exp (-2 * t) * (1 / 2 - 1 / 4) := by
  have h := neutral_transient.neutral_single_total (by norm_num) (by norm_num) (by norm_num)
    (fun s _ => by norm_num [colonized, Fin.sum_univ_one]; ring) ht
  norm_num [Fin.sum_univ_one] at h ⊢
  exact h

/-- A full endemic equilibrium, including the same-strain double compartment. -/
private theorem endemic_solution :
    IsSolution (N := 1) 2 (3 / 4) (1 / 4) (fun _ _ => 1) (fun _ => 1 / 2)
      (fun _ _ => 1 / 4) (fun _ _ _ => 1 / 4) := by
  refine ⟨fun t _ => (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv ?_,
    fun t _ _ => (hasDerivAt_const t (1 / 4 : ℝ)).congr_deriv ?_,
    fun t _ _ _ => (hasDerivAt_const t (1 / 4 : ℝ)).congr_deriv ?_⟩ <;>
    norm_num [carriage, Fin.sum_univ_one]

/-- The neutral mode hypotheses are jointly satisfied, with decay rate `7/4`. -/
example : 0 < (7 / 4 : ℝ) := by
  have h := (endemic_solution.neutral_modes (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by norm_num [colonized, Fin.sum_univ_one])
    (by norm_num [Fin.sum_univ_one])).1
  convert h using 1
  norm_num

/-- The diagonal double acquisition satisfies the full equilibrium formula. -/
example : (1 / 4 : ℝ) = 2 / 1 * (1 / 4) * 1 * (1 / 2) := by
  have h := endemic_solution.double_eq_of_stationary (by norm_num) (t := 0) le_rfl 0 0
    (hasDerivAt_const 0 (1 / 4 : ℝ))
  norm_num [carriage, Fin.sum_univ_one] at h ⊢

end DomainsTest.Biology.Epidemiology.CoColonizationSIS
