/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.EvolvingSets
import Mathlib.Tactic

/-! # Evolving sets on a nonreversible three-state walk with unequal stationary weights -/

noncomputable section
namespace MathlibExtTest.EvolvingSets
open Finset Matrix Real
open MathlibExt.Probability.EvolvingSet
open MathlibExt.Probability.MarkovChainConductance (conductance)
open MathlibExt.Probability.MarkovMixing (tvDist)

private abbrev V := Fin 3
private def step : Matrix V V ℝ := !![3 / 4, 1 / 4, 0; 0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2]
private def walk : StochasticMatrix 2 where
  prob := step
  nonneg := by intro x y; fin_cases x <;> fin_cases y <;> norm_num [step]
  row_sum := by intro x; fin_cases x <;> norm_num [step, Fin.sum_univ_succ]
private def weight : V → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private lemma pos (x : V) : 0 < weight x := by fin_cases x <;> norm_num [weight]
private lemma stat (y : V) : ∑ x, weight x * walk.prob x y = weight y := by
  fin_cases y <;> norm_num [weight, walk, step, Fin.sum_univ_succ]
private lemma total : ∑ x, weight x = 1 := by norm_num [weight, Fin.sum_univ_succ]
private lemma lazy (x : V) : 1 / 2 ≤ walk.prob x x := by fin_cases x <;> norm_num [walk, step]
example : weight 0 * walk.prob 0 1 ≠ weight 1 * walk.prob 1 0 := by norm_num [weight, walk, step]

private lemma thresholds (y : V) : inflow walk weight {0} y = ![3 / 4, 1 / 2, 0] y := by
  fin_cases y <;> norm_num [inflow, walk, step, weight]
private lemma comps : (∅ : Finset V)ᶜ = {0, 1, 2} ∧ ({0} : Finset V)ᶜ = {1, 2} ∧
    ({0, 1} : Finset V)ᶜ = {2} ∧ ({1} : Finset V)ᶜ = {0, 2} := by decide +kernel

-- Positive-probability successor sets are nested. In particular observing vertex 1
-- implies observing 0; treating their memberships as independent would give mass 3/8,
-- not 1/2, to the joint observation. Vertex 2 is not a possible one-step destination.
example : kernel walk weight {0} ∅ = 1 / 4 ∧ kernel walk weight {0} {0} = 1 / 4 ∧
    kernel walk weight {0} {0, 1} = 1 / 2 ∧ kernel walk weight {0} {1} = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := comps
  simp only [kernel_entry, h₀, h₁, h₂, h₃, image_insert, image_singleton, image_empty, thresholds]
  norm_num [Finset.min'_insert, Finset.max'_insert]

-- At time two, membership of 1 has probability 5/8, not the row entry 5/16.
-- The ratio of the stationary weights in the recovery formula is essential.
example : (∑ T : Finset V, if (1 : V) ∈ T then (kernel walk weight ^ 2) {0} T else 0) = 5 / 8 := by
  have h := membership_power walk weight pos stat 2 0 1
  have xy : (walk.toMatrix ^ 2) 0 1 = 5 / 16 := by
    rw [pow_two, Matrix.mul_apply]
    norm_num [StochasticMatrix.toMatrix, walk, step, Fin.sum_univ_succ]
  rw [xy, show weight 1 = 1 / 4 by norm_num [weight],
    show weight 0 = 1 / 2 by norm_num [weight]] at h
  linarith

private lemma cut (S : Finset V) (p : 0 < ∑ x ∈ S, weight x) (h : (∑ x ∈ S, weight x) ≤ 1 / 2) :
    1 / 4 ≤ conductance walk.prob weight S := by
  have all : ∀ s : Finset V, s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨
      s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by
    decide +kernel
  rcases all S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [conductance, walk, step, weight, show (univ : Finset V) = {0, 1, 2} by decide] at *

-- An actual conductance certificate yields a TV bound for arbitrary time even though
-- detailed balance fails. Compare that bound with the exact TV at time one.
example (t : ℕ) (x : V) : tvDist ((walk.toMatrix ^ t) x) weight ≤ 2 * (31 / 32 : ℝ) ^ t := by
  have h := tv_mixing walk weight pos stat lazy total (phi := 1 / 4) (by norm_num) cut (by norm_num)
    (m := 1 / 4) (by norm_num) (fun z ↦ by fin_cases z <;> norm_num [weight]) t x
  convert h using 1; norm_num; ring
example : tvDist (walk.toMatrix 0) weight = 1 / 4 := by
  norm_num [tvDist, StochasticMatrix.toMatrix, walk, step, weight, Fin.sum_univ_succ]

-- On the larger starting side {0,1}, the lower half gives the full set, but the
-- upper half loses volume. These are unnormalized integrals, not conditional means.
example : let F (a b : ℝ) := ∑ T : Finset V,
    (MeasureTheory.volume.restrict (Set.Ioc a b)).real (update walk weight {0, 1} ⁻¹' {T}) *
      ∑ y ∈ T, weight y
    F 0 (1 / 2) = 1 / 2 ∧ F (1 / 2) 1 = 1 / 4 := by
  intro F
  have h := lazy_half_volumes walk weight pos stat lazy ({0, 1} : Finset V)
  have q : ∑ y ∈ ({0, 1} : Finset V)ᶜ, weight y * inflow walk weight {0, 1} y = 1 / 8 := by
    rw [comps.2.2.1]; norm_num [inflow, walk, step, weight]
  have d : (∑ y ∈ ({0, 1} : Finset V), weight y) = 3 / 4 := by norm_num [weight]
  change F 0 (1 / 2) = _ ∧ F (1 / 2) 1 = _ at h
  rw [q, d] at h; norm_num at h; exact h

-- Positive normalized weights need not be stationary. With uniform weights for this
-- same walk, the incoming threshold at 0 exceeds 1 and the full set can lose vertex 1.
example :
    let w := fun _ : V ↦ (1 / 3 : ℝ)
    inflow walk w univ 0 = 5 / 4 ∧ kernel walk w univ univ = 3 / 4 ∧
      kernel walk w univ {0, 2} = 1 / 4 := by
  intro w
  have rates (y : V) : inflow walk w univ y = ![5 / 4, 3 / 4, 1] y := by
    fin_cases y <;> norm_num [inflow, walk, step, w, Fin.sum_univ_succ]
  have im : (univ : Finset V).image (inflow walk w univ) = {5 / 4, 3 / 4, 1} := by
    rw [funext rates, show (univ : Finset V) = {0, 1, 2} by decide]
    simp
  refine ⟨rates 0, ?_, ?_⟩
  · simp only [kernel_entry, compl_univ, image_empty, im]
    norm_num [Finset.min'_insert, Finset.max'_insert]
  · rw [kernel_entry, show ({0, 2} : Finset V)ᶜ = {1} by decide]
    simp only [image_insert, image_singleton, rates]
    norm_num [Finset.min'_insert, Finset.max'_insert]

end MathlibExtTest.EvolvingSets
