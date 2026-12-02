/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CohenGrossberg
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter MeasureTheory Topology
open Domains.Biology.Neuroscience.CohenGrossberg
open WantedExt.Biology.Neuroscience.CohenGrossbergWanted

private def amplification : Fin 2 → ℝ → ℝ := fun _ _ => 1
private def input : Fin 2 → ℝ → ℝ := fun _ _ => 5
private def signal : Fin 2 → ℝ → ℝ := fun _ => id
private def coupling : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1
private def path (s : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 + 3 * s else 2 + 4 * s
private def velocity (i : Fin 2) : ℝ := if i = 0 then 3 else 4

-- With zero diagonal and unit cross-coupling, the velocities at (1, 2) are (3, 4).
-- The two constant-integrand terms give -35s; the two cross terms give the product.
private theorem model_values (s : ℝ) :
    field amplification input signal coupling (path 0) = velocity ∧
      lyapunov input signal coupling (path 0) (path s) =
        -35 * s + (1 + 3 * s) * (2 + 4 * s) := by
  constructor
  · funext i
    rw [field_apply, Matrix.mulVec_apply_eq_sum]
    fin_cases i <;> norm_num [amplification, input, signal, coupling, path, velocity,
      Fin.sum_univ_two]
  · rw [lyapunov_eq]
    norm_num [dotProduct, Matrix.mulVec_apply_eq_sum, input, signal, coupling, path, Fin.sum_univ_two,
      intervalIntegral.integral_const]
    ring

-- Compute the left side from the elementary polynomial, without the Lyapunov theorem.
example : HasDerivAt (fun s => lyapunov input signal coupling (path 0) (path s)) (-25) 0 := by
  rw [show (fun s => lyapunov input signal coupling (path 0) (path s)) =
    (fun s => -35 * s + (1 + 3 * s) * (2 + 4 * s)) from funext fun s => (model_values s).2]
  have h := hasDerivAt_id (0 : ℝ)
  have h₁ := (h.const_mul 3).const_add (1 : ℝ)
  have h₂ := (h.const_mul 4).const_add (2 : ℝ)
  convert (h.const_mul (-35)).fun_add (h₁.fun_mul h₂) using 1 <;> norm_num [id]

-- Compute the right side separately: the two dissipation terms are 9 and 16.
example :
    let rhs := -∑ i, amplification i (path 0 i) * deriv (signal i) (path 0 i) *
      (input i (path 0 i) - ∑ k, coupling i k * signal k (path 0 k)) ^ 2
    rhs = (-25 : ℝ) ∧ rhs ≤ 0 := by
  norm_num [amplification, input, signal, coupling, path, Fin.sum_univ_two]

-- Client API on the same genuinely coupled model, at a point where the derivative is negative.
example : HasDerivAt (fun s => lyapunov input signal coupling (path 0) (path s)) (-25) 0 := by
  have hstd : StandingHypotheses amplification input signal coupling :=
    StandingHypotheses.mk
      (fun i j => by simp [coupling, eq_comm])
      (fun i j => by by_cases h : i = j <;> simp [coupling, h])
      (fun _ => continuous_const.continuousOn)
      (fun _ _ _ => zero_lt_one)
      (fun _ => continuous_const.continuousOn)
      (fun _ _ h => h)
      (fun _ => differentiable_id.differentiableOn)
      (fun _ => monotone_id.monotoneOn _)
  have hd : ∀ i, ContDiffOn ℝ 1 (signal i) (Set.Ioi 0) :=
    fun _ => contDiff_id.contDiffOn
  have hpos : ∀ i, 0 < path 0 i := by
    intro i
    fin_cases i <;> norm_num [path]
  have hpath : HasDerivAt path (field amplification input signal coupling (path 0)) 0 := by
    rw [(model_values 0).1, hasDerivAt_pi]
    intro i
    have h := hasDerivAt_id (0 : ℝ)
    fin_cases i
    · simpa [path, velocity] using (h.const_mul 3).const_add (1 : ℝ)
    · simpa [path, velocity] using (h.const_mul 4).const_add (2 : ℝ)
  have h := (hasDerivAt_lyapunov amplification input signal coupling hstd hd (path 0) hpos
    path 0 hpath hpos).1
  norm_num [amplification, input, signal, coupling, path, Fin.sum_univ_two] at h
  exact h

-- An uncoupled coordinate with a(x) = x and b(x) = -1 solves x' = -x.
private noncomputable def decayPath (t : ℝ) : Unit → ℝ := fun _ => Real.exp (-t)

private theorem decay_solution (t : ℝ) :
    HasDerivWithinAt decayPath
      (field (fun _ => id) (fun _ _ => -1) (fun _ _ => 0) 0 (decayPath t)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  rw [field_apply]
  simpa [decayPath] using ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt

-- Check both conclusions independently of the theorem on a nonconstant solution.
example (t : ℝ) (ht : 0 ≤ t) : 0 < decayPath t () ∧ decayPath t () ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

-- This model uses the finite-input / divergent reciprocal integral boundary hypothesis.
private theorem lintegral_one_div_Ioc :
    ∫⁻ z in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / z) = ⊤ := by
  by_contra! h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun z : ℝ => 1 / z :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hz => one_div_nonneg.mpr hz.1.le
  have hint : IntegrableOn (fun z : ℝ => 1 / z) (Set.Ioc 0 1) :=
    ⟨(measurable_const.div measurable_id).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.mpr h)⟩
  have hinterval : IntervalIntegrable (fun z : ℝ => z⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa only [one_div] using hint
  simp [intervalIntegrable_inv_iff] at hinterval

example : (∀ t ≥ 0, 0 < decayPath t ()) ∧ ∃ M, ∀ t ≥ 0, decayPath t () ≤ M := by
  let a : Unit → ℝ → ℝ := fun _ => id
  let b : Unit → ℝ → ℝ := fun _ _ => -1
  let d : Unit → ℝ → ℝ := fun _ _ => 0
  let C : Matrix Unit Unit ℝ := 0
  have hstd : StandingHypotheses a b d C :=
    StandingHypotheses.mk (by simp [C]) (by simp [C])
      (fun _ => continuous_id.continuousOn) (fun _ _ h => h)
      (fun _ => continuous_const.continuousOn) (by simp [d])
      (fun _ => differentiable_const _ |>.differentiableOn)
      (fun _ => monotone_const.monotoneOn _)
  have hbdry : BoundaryHypotheses a b d C := BoundaryHypotheses.mk
    (fun _ => ⟨-1, by norm_num, Eventually.of_forall (by simp [b, C])⟩)
    (fun _ => Or.inr ⟨⟨-1, tendsto_const_nhds⟩, 1, zero_lt_one, lintegral_one_div_Ioc⟩)
  obtain ⟨hpos, M, hM⟩ := pos_and_bounded a b d C hstd hbdry decayPath
    (fun t _ => decay_solution t) (fun _ => Real.exp_pos _)
  exact ⟨fun t ht => hpos t ht (), M, fun t ht => hM t ht ()⟩
