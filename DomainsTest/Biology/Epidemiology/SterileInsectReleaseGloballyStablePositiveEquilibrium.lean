/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for positive-equilibrium stability

The offspring number is two. The convergence tests distinguish an initially aquatic population
from an initially female population. An explicit male perturbation tests exponential decay with
strictly positive initial error.
-/

@[expose] public section

open Filter Topology Real Set

namespace DomainsTest.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

open Domains.Biology.Epidemiology.SterileInsectRelease
open Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

private noncomputable def params : Params where
  βE := 8
  K := 4
  νE := 1
  ν := 1 / 2
  δE := 1
  δM := 1
  δF := 1
  δs := 1
  γ := 1
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

private lemma supercritical : 1 < offspringNumber params := by
  norm_num [offspringNumber, params]

private lemma equilibrium : positiveEquilibrium params = (2, 1, 1) := by
  norm_num [positiveEquilibrium, offspringNumber, params]

example (E M F : ℝ → ℝ) (hs : IsSolution params E M F) (hE : E 0 = 1) (hF : F 0 = 0) :
    Tendsto E atTop (𝓝 2) ∧ Tendsto M atTop (𝓝 1) ∧ Tendsto F atTop (𝓝 1) := by
  have hi : E 0 ≠ 0 ∨ F 0 ≠ 0 := by rw [hE, hF]; norm_num
  simpa only [equilibrium] using (globallyStable_positiveEquilibrium supercritical).1 E M F hs hi

example (E M F : ℝ → ℝ) (hs : IsSolution params E M F) (hE : E 0 = 0) (hF : F 0 = 1) :
    Tendsto E atTop (𝓝 2) ∧ Tendsto M atTop (𝓝 1) ∧ Tendsto F atTop (𝓝 1) := by
  have hi : E 0 ≠ 0 ∨ F 0 ≠ 0 := by rw [hE, hF]; norm_num
  simpa only [equilibrium] using (globallyStable_positiveEquilibrium supercritical).1 E M F hs hi

private lemma perturbed_solution {ε : ℝ} (hε : 0 < ε) :
    IsSolution params (fun _ => 2) (fun t => 1 + ε * exp (-t)) (fun _ => 1) := by
  intro t ht
  have hE : HasDerivWithinAt (fun _ : ℝ => (2 : ℝ))
      (aquaticField params 2 1) (Ici 0) t := by
    convert (hasDerivAt_const t (2 : ℝ)).hasDerivWithinAt using 1
    norm_num [aquaticField, params]
  have hM : HasDerivWithinAt (fun t => 1 + ε * exp (-t))
      (maleField params 2 (1 + ε * exp (-t))) (Ici 0) t := by
    have h := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul ε).const_add 1
    refine h.hasDerivWithinAt.congr_deriv ?_
    norm_num [maleField, params]
  have hF : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ))
      (femaleField params 2 1) (Ici 0) t := by
    convert (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt using 1
    norm_num [femaleField, params]
  exact ⟨hE, hM, hF, by norm_num, by positivity, by norm_num⟩

example : ∃ ε C lam : ℝ, 0 < ε ∧ 0 < lam ∧ ∀ t, 0 ≤ t →
    ε * exp (-t) ≤ C * exp (-lam * t) * ε := by
  obtain ⟨δ, C, lam, hδ, hlam, hbound⟩ := (globallyStable_positiveEquilibrium supercritical).2
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsmall : |(2 : ℝ) - (positiveEquilibrium params).1| +
      |(1 + ε * exp (-(0 : ℝ))) - (positiveEquilibrium params).2.1| +
      |(1 : ℝ) - (positiveEquilibrium params).2.2| < δ := by
    rw [equilibrium]
    simp only [sub_self, abs_zero, zero_add, add_zero, neg_zero, exp_zero, mul_one,
      add_sub_cancel_left, abs_of_pos hε]
    dsimp [ε]
    linarith
  refine ⟨ε, C, lam, hε, hlam, ?_⟩
  intro t ht
  have h := hbound (fun _ => 2) (fun t => 1 + ε * exp (-t)) (fun _ => 1)
    (perturbed_solution hε) hsmall t ht
  rw [equilibrium] at h
  simpa only [sub_self, abs_zero, zero_add, add_zero, neg_zero, exp_zero, mul_one,
    add_sub_cancel_left, abs_of_pos hε, abs_of_pos (mul_pos hε (exp_pos (-t)))] using h

end DomainsTest.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium
