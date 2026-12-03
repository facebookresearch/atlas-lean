/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LogGompertz
import Mathlib.Tactic.NormNum

/-! # Boundary examples for the forced log-Gompertz model -/

-- This file checks the public API without exporting any declarations.
set_option linter.privateModule false

open Domains.Biology.CancerGenomics.LogGompertz Filter Topology Set

namespace DomainsTest.Biology.CancerGenomics.LogGompertz

private noncomputable def oneDrug : Model Unit Unit where
  volume := 2
  volume_pos := by norm_num
  elim := fun _ ↦ 1
  elim_pos := fun _ ↦ zero_lt_one
  threshold := fun _ ↦ 1
  growth := 1
  growth_pos := zero_lt_one
  potency := fun _ _ ↦ 1
  potency_pos := fun _ _ ↦ zero_lt_one
  resistance := fun _ _ ↦ 0
  resistance_nonneg := fun _ _ ↦ le_rfl

-- Nonconstant input is allowed in the concentration IVP.
example : WellPosedOn 2 0 (fun t c : ℝ ↦ -c + t / 2) := by
  simpa [oneDrug] using (oneDrug.wellPosed (T := 2) (by norm_num) (fun _ t ↦ t)
    (fun _ ↦ continuousOn_id) (fun _ ↦ 1) (fun _ ↦ 3)).1 ()

-- For constant input, use the existing concentration curve in the log-population IVP.
example : WellPosedOn 2 1 (fun t p : ℝ ↦ 3 - p - max 0
    (MathlibExt.Biology.Biophysics.CompartmentKinetics.concentration 2 2 1 0 t - 1)) := by
  have hc := oneDrug.solvesOn_concentration () 1 2
  have hp := (oneDrug.wellPosed (T := 2) (by norm_num) (fun _ _ ↦ 1)
    (fun _ ↦ continuousOn_const) (fun _ ↦ 1) (fun _ ↦ 3)).2 _ (fun _ ↦ hc) ()
  simpa [oneDrug, Model.forcing, Model.effective] using hp

-- Two drugs, with different potency and resistance, contribute additively. After one time unit
-- the second contribution is attenuated, not amplified. These are dimensionless test values.
private noncomputable def twoDrugs : Model Bool Unit where
  volume := 1
  volume_pos := zero_lt_one
  elim := fun _ ↦ 1
  elim_pos := fun _ ↦ zero_lt_one
  threshold := fun _ ↦ 0
  growth := 1
  growth_pos := zero_lt_one
  potency := fun d _ ↦ if d then 2 else 1
  potency_pos := fun d _ ↦ by cases d <;> norm_num
  resistance := fun d _ ↦ if d then 1 else 0
  resistance_nonneg := fun d _ ↦ by cases d <;> norm_num

example : twoDrugs.forcing () 1 (fun d ↦ if d then 3 else 4) = 6 * Real.exp (-1) + 4 := by
  simp [Model.forcing, twoDrugs]
  ring

-- Volume two, half steps, and a per-step amount of two give 0, 1, 3/2, not 0, 1/2, 3/4.
example : let C := concentrationEuler 1 2 (1 / 2) (fun _ ↦ 2) 0
    C 1 = 1 ∧ C 2 = 3 / 2 ∧ oneDrug.effective () (C 0) = 0 ∧
      oneDrug.effective () (C 1) = 0 ∧ oneDrug.effective () (C 2) = 1 / 2 := by
  norm_num [concentrationEuler, Model.effective, oneDrug]

-- At the order endpoint hΛ = 1, only the last preterminal forcing contributes. Two nonempty
-- scenarios have different initial values and capacities, but the same comparison holds in both.
example (k : Fin 2) :
    let init := fun (j : Fin 2) (_ : Unit) ↦ (j.val : ℝ) + 1
    let cap := fun (j : Fin 2) (_ : Unit) ↦ (j.val : ℝ) + 3
    let E₁ := fun (_ : Unit) (s : ℕ) ↦ if s < 2 then (1 : ℝ) else 0
    let E₂ := fun (_ : Unit) (s : ℕ) ↦ if s < 2 then (0 : ℝ) else 1
    oneDrug.logPopulation 1 (init k) (cap k) E₁ () 2 ≤
      oneDrug.logPopulation 1 (init k) (cap k) E₂ () 2 := by
  intro init cap E₁ E₂
  refine oneDrug.logPopulation_le_of_profile_le zero_lt_one (by norm_num [oneDrug])
    init cap (E₁ := E₁) (E₂ := E₂) ?_ k ()
  intro d s hs
  simp only [E₁, E₂, ite_eq_left hs, zero_le_one]

-- A strict witness at the endpoint, and a strict reversal at the second step for hΛ = 3/2
-- (inside the stability interval): order preservation is stronger than absolute stability.
private def pulse (_ : Unit) (s : ℕ) : ℝ := if s = 0 then 1 else 0

example : oneDrug.logPopulation 1 (fun _ ↦ 0) (fun _ ↦ 0) pulse () 1 <
    oneDrug.logPopulation 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) () 1 ∧
    oneDrug.logPopulation (3 / 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) () 2 <
    oneDrug.logPopulation (3 / 2) (fun _ ↦ 0) (fun _ ↦ 0) pulse () 2 := by
  norm_num [Model.logPopulation, logEuler, Model.forcing, oneDrug, pulse]

-- A bounded, nonconstant input need not make the solution converge: stability concerns
-- bounded state and decay of differences with the same input, not an equilibrium assumption.
example : Stable (logEuler 1 (3 / 2) 1 (fun n ↦ (-1 : ℝ) ^ n)) := by
  apply logEuler_stable zero_lt_one (by norm_num) (by norm_num) (B := 1)
  intro n
  simp [abs_pow]

-- A sign flip preserves the absolute gap between initial values one and zero.
private theorem not_stable_of_sign_flip {x : ℝ → ℕ → ℝ} (start : ∀ z, x z 0 = z)
    (step : ∀ z n, x z (n + 1) = -x z n) : ¬ Stable x := by
  have gap (n : ℕ) : |x 1 n - x 0 n| = 1 := by
    induction n with
    | zero => simp [start]
    | succ n ih => simpa only [step, neg_sub_neg, abs_sub_comm (x 0 n)] using ih
  intro hs
  have ht : Tendsto (fun n ↦ |x 1 n - x 0 n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp (hs.2 1 0)
  simp_rw [gap] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

-- At the excluded concentration-stability endpoint hξ = 2, zero input gives a sign flip.
example : ¬ Stable (concentrationEuler 1 2 2 (fun _ ↦ 0)) := by
  let x := concentrationEuler 1 2 2 (fun _ ↦ 0)
  apply not_stable_of_sign_flip (x := x) (fun _ ↦ rfl)
  intro z n
  change x z n - 2 * 1 * x z n + 0 / 2 = -x z n
  ring

-- At the excluded log-population endpoint hΛ = 2, zero capacity and forcing give a sign flip.
example : ¬ Stable (logEuler 1 2 0 (fun _ ↦ 0)) := by
  let p := logEuler 1 2 0 (fun _ ↦ 0)
  apply not_stable_of_sign_flip (x := p) (fun _ ↦ rfl)
  intro z n
  change p z n + 2 * (1 * (0 - p z n) - 0) = -p z n
  ring

-- The product bound alone is not enough: a negative step reverses the first-step comparison.
example : oneDrug.growth * (-1) ≤ 1 ∧ (∀ d s, 0 ≤ pulse d s) ∧
    oneDrug.logPopulation (-1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) () 1 <
      oneDrug.logPopulation (-1) (fun _ ↦ 0) (fun _ ↦ 0) pulse () 1 := by
  refine ⟨by norm_num [oneDrug], fun _ s ↦ ?_, ?_⟩
  · by_cases hs : s = 0 <;> simp [pulse, hs]
  · norm_num [Model.logPopulation, logEuler, Model.forcing, oneDrug, pulse]

-- With no time elapsed, neither the chosen input nor the capacity modifies the initial log count.
example (h pCap z : ℝ) (F : ℕ → ℝ) : logEuler 1 h pCap F z 0 = z := rfl

end DomainsTest.Biology.CancerGenomics.LogGompertz
