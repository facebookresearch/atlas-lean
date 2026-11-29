/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoColonizationSIS
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the N-strain SIS model

The one-strain cases keep the double acquisition compartment. One solution checks nonzero
aggregate derivatives at time zero; another starts on the endemic aggregate slice away from `I*`.
-/

open scoped BigOperators Topology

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

/-- A single ordered off-diagonal compartment contributes half to each strain. -/
example :
    let I : ℝ → Fin 2 → ℝ := fun _ i => if i = 0 then 1 / 8 else 0
    let I₂ : ℝ → Fin 2 → Fin 2 → ℝ := fun _ i j => if i = 0 ∧ j = 1 then 1 / 4 else 0
    carriage I I₂ 0 0 = 1 / 4 ∧ carriage I I₂ 0 1 = 1 / 8 ∧
      colonized I I₂ 0 = 3 / 8 := by
  norm_num [carriage, colonized, Fin.sum_univ_two]

/-- The two strains are assigned signs `+1` and `-1`. -/
private noncomputable def modeSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The decaying mode at rate `7/4` in the example with `β = 2`, `m = k = 1`. -/
private noncomputable def modeExp (t : ℝ) : ℝ := Real.exp (-(7 / 4) * t)

/-- Single colonization on the fixed-prevalence slice, with a nonzero strain mode. -/
private noncomputable def modeSingle (t : ℝ) (i : Fin 2) : ℝ :=
  1 / 8 + modeSign i * modeExp t / 16

/-- The ordered double compartments solving the forced linear equations for `modeSingle`. -/
private noncomputable def modeDouble (t : ℝ) (i j : Fin 2) : ℝ :=
  1 / 16 - (modeSign i / 24 + modeSign j / 192) * modeExp t -
    modeSign i * modeSign j * modeExp t ^ 2 / 1280

private theorem modeExp_deriv (t : ℝ) : HasDerivAt modeExp (-(7 / 4) * modeExp t) t := by
  unfold modeExp
  convert ((hasDerivAt_id' t).const_mul (-(7 / 4) : ℝ)).exp using 1
  ring

private theorem mode_carriage (t : ℝ) (i : Fin 2) :
    carriage modeSingle modeDouble t i = 1 / 4 + modeSign i * modeExp t / 64 := by
  fin_cases i <;> norm_num [carriage, modeSingle, modeDouble, modeSign, Fin.sum_univ_two] <;> ring

private theorem mode_aggregate (t : ℝ) : colonized modeSingle modeDouble t = 1 / 2 := by
  norm_num [colonized, modeSingle, modeDouble, modeSign, Fin.sum_univ_two]
  ring

/-- An exact two-strain neutral trajectory with nonzero imbalance between singles and carriage. -/
private theorem mode_solution :
    IsSolution 2 (3 / 4) (1 / 4) (fun _ _ => 1) (fun _ => 1 / 2) modeSingle modeDouble where
  hasDerivAt_susceptible t _ := by
    refine (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv ?_
    norm_num [Fin.sum_univ_two, mode_carriage, modeSign]
    ring
  hasDerivAt_single t _ i := by
    have h := (((modeExp_deriv t).const_mul (modeSign i)).div_const 16).const_add (1 / 8)
    refine h.congr_deriv ?_
    norm_num [mode_carriage, Fin.sum_univ_two, modeSingle, show modeSign 0 = 1 by
      norm_num [modeSign], show modeSign 1 = -1 by norm_num [modeSign]]
    ring
  hasDerivAt_double t _ i j := by
    have h := ((modeExp_deriv t).const_mul (modeSign i / 24 + modeSign j / 192)).const_sub (1 / 16)
    have hsq := ((modeExp_deriv t).pow 2).const_mul (modeSign i * modeSign j)
    refine (h.sub (hsq.div_const 1280)).congr_deriv ?_
    norm_num [mode_carriage, modeSingle, modeDouble]
    ring

/-- At `t = 1`, strain zero keeps its `z` and its initially nonzero `H` decays at rate `7/4`. -/
example :
    let x := fun t => modeSingle t 0 / (1 / 4)
    let y := fun t => carriage modeSingle modeDouble t 0 / (1 / 2)
    let H := fun t => (2 / 7) * (x t - y t)
    let z := fun t => x t + (8 / 7) * (y t - x t)
    z 1 = z 0 ∧ H 0 = 1 / 16 ∧ H 1 = (1 / 16) * Real.exp (-(7 / 4)) := by
  intro x y H z
  have h := (mode_solution.neutral_modes (by norm_num) (by norm_num) (by norm_num)
    (fun t _ => by norm_num [mode_aggregate])
    (by norm_num [modeSingle, modeSign, Fin.sum_univ_two]; ring)).2 1 (by norm_num)
  have hzH := h.2 (0 : Fin 2)
  have hm : z 1 = z 0 ∧ H 1 = H 0 * Real.exp (-(7 / 4)) := by
    norm_num [z, H, x, y] at hzH ⊢
    exact hzH
  have h₀ : H 0 = 1 / 16 := by
    norm_num [H, x, y, modeSingle, mode_carriage, modeSign, modeExp]
  exact ⟨hm.1, h₀, h₀ ▸ hm.2⟩

/-- A neutral transient with `I(0) ≠ I*` also satisfies the physical solution hypotheses. -/
private theorem physical_neutral_transient :
    IsPhysicalSolution (N := 1) 2 (3 / 4) (1 / 4) (fun _ _ => 1) (fun _ => 1 / 2)
      (fun t _ => (1 + Real.exp (-2 * t)) / 4) (fun t _ _ => (1 - Real.exp (-2 * t)) / 4) where
  toIsSolution := neutral_transient
  strains_pos := by norm_num
  transmission_nonneg := by norm_num
  clearance_nonneg := by norm_num
  mortality_nonneg := by norm_num
  exit_pos := by norm_num
  factors_pos _ _ := by norm_num
  susceptible_nonneg _ _ := by norm_num
  single_nonneg _ _ _ := by positivity
  double_nonneg t ht _ _ := by
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by norm_num)
  initial_total := by norm_num [colonized, Fin.sum_univ_one]

/-- The common-frequency limit applies to the physical trajectory with no initial doubles. -/
example : Filter.Tendsto (fun t : ℝ => (1 + Real.exp (-2 * t)) / 4)
    Filter.atTop (𝓝 (1 / 4)) := by
  have h := (physical_neutral_transient.neutral_tendsto_frequencies (by norm_num)
    (fun t _ => by norm_num [colonized, Fin.sum_univ_one]; ring)).1
  norm_num [Fin.sum_univ_one] at h
  simpa only [neg_mul] using h

/-- The initially normalized physical transient stays normalized. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) + colonized (N := 1) (fun s _ => (1 + Real.exp (-2 * s)) / 4)
      (fun s _ _ => (1 - Real.exp (-2 * s)) / 4) t = 1 :=
  physical_neutral_transient.total_eq_one ht

end DomainsTest.Biology.Epidemiology.CoColonizationSIS
