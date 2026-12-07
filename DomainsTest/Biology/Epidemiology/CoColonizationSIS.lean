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

/-- The two neutral strains have unequal weights, `1/4` and `3/4`. -/
private noncomputable def splitWeight (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4

/-- Split the total singles of the one-strain transient by the strain weights. -/
private noncomputable def splitSingle (t : ℝ) (i : Fin 2) : ℝ :=
  splitWeight i * ((1 + Real.exp (-2 * t)) / 4)

/-- Split the total doubles by the product of the ordered strains' weights. -/
private noncomputable def splitDouble (t : ℝ) (i j : Fin 2) : ℝ :=
  (splitWeight i * splitWeight j) * ((1 - Real.exp (-2 * t)) / 4)

private theorem split_carriage (t : ℝ) (i : Fin 2) :
    carriage splitSingle splitDouble t i = splitWeight i / 2 := by
  norm_num [carriage, splitSingle, splitDouble, Fin.sum_univ_two,
    show splitWeight 0 = 1 / 4 by norm_num [splitWeight],
    show splitWeight 1 = 3 / 4 by norm_num [splitWeight]]
  ring

private theorem split_aggregate (t : ℝ) : colonized splitSingle splitDouble t = 1 / 2 := by
  norm_num [colonized, splitSingle, splitDouble, splitWeight, Fin.sum_univ_two]
  ring

/-- A two-strain physical solution with unequal strain shares and initially no doubles. -/
private theorem split_solution :
    IsPhysicalSolution 2 (3 / 4) (1 / 4) (fun _ _ => 1) (fun _ => 1 / 2)
      splitSingle splitDouble where
  toIsSolution := {
    hasDerivAt_susceptible := fun t _ => (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by
      norm_num [Fin.sum_univ_two, split_carriage, splitWeight])
    hasDerivAt_single := fun t _ i => by
      have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      refine (((he.const_add 1).div_const 4).const_mul (splitWeight i)).congr_deriv ?_
      norm_num [split_carriage, splitSingle, Fin.sum_univ_two,
        show splitWeight 0 = 1 / 4 by norm_num [splitWeight],
        show splitWeight 1 = 3 / 4 by norm_num [splitWeight]]
      ring
    hasDerivAt_double := fun t _ i j => by
      have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      refine (((he.const_sub 1).div_const 4).const_mul (splitWeight i * splitWeight j))
        |>.congr_deriv ?_
      norm_num [split_carriage, splitSingle, splitDouble]
      ring }
  strains_pos := by norm_num
  transmission_nonneg := by norm_num
  clearance_nonneg := by norm_num
  mortality_nonneg := by norm_num
  exit_pos := by norm_num
  factors_pos _ _ := by norm_num
  susceptible_nonneg _ _ := by norm_num
  single_nonneg t _ i := by
    have hi : 0 ≤ splitWeight i := by unfold splitWeight; split <;> norm_num
    unfold splitSingle
    positivity
  double_nonneg t ht i j := by
    have hw (l : Fin 2) : 0 ≤ splitWeight l := by unfold splitWeight; split <;> norm_num
    have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg (hw i) (hw j)) (div_nonneg (sub_nonneg.mpr he) (by norm_num))
  initial_total := by norm_num [split_aggregate]

/-- Total singles start at `1/2`, not the equilibrium value `1/4`. -/
example : (∑ i, splitSingle 0 i) = 1 / 2 := by
  norm_num [splitSingle, splitWeight, Fin.sum_univ_two]

/-- Both strains have the same three limiting shares for their respective weights. -/
example :
    Filter.Tendsto (fun t => ∑ i, splitSingle t i) Filter.atTop (𝓝 (1 / 4)) ∧
    ∀ i : Fin 2,
      Filter.Tendsto (fun t => carriage splitSingle splitDouble t i / (1 / 2))
        Filter.atTop (𝓝 (splitWeight i)) ∧
      Filter.Tendsto (fun t => splitSingle t i / (1 / 4)) Filter.atTop (𝓝 (splitWeight i)) ∧
      Filter.Tendsto (fun t => (carriage splitSingle splitDouble t i - splitSingle t i) / (1 / 4))
        Filter.atTop (𝓝 (splitWeight i)) := by
  have h := split_solution.neutral_tendsto_frequencies (by norm_num)
    (fun t _ => by norm_num [split_aggregate])
  obtain ⟨hI, z, _, hz⟩ := h
  refine ⟨?_, fun i => ?_⟩
  · norm_num at hI ⊢
    exact hI
  have hi := hz i
  norm_num at hi
  obtain ⟨_, hJ, hsingle, hdouble⟩ := hi
  have hconst : Filter.Tendsto (fun t => carriage splitSingle splitDouble t i / (1 / 2))
      Filter.atTop (𝓝 (splitWeight i)) := by
    have he (t : ℝ) : carriage splitSingle splitDouble t i / (1 / 2) = splitWeight i := by
      rw [split_carriage]
      ring
    simpa only [he] using (tendsto_const_nhds (x := splitWeight i) :
      Filter.Tendsto (fun _ : ℝ => splitWeight i) Filter.atTop (𝓝 (splitWeight i)))
  have hzi := tendsto_nhds_unique hJ hconst
  simpa [hzi] using And.intro hJ (And.intro hsingle hdouble)

/-- The initially normalized physical transient stays normalized. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) + colonized splitSingle splitDouble t = 1 :=
  split_solution.total_eq_one ht

end DomainsTest.Biology.Epidemiology.CoColonizationSIS
