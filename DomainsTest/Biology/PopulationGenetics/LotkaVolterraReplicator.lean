/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for the partial-change theorem for Lotka–Volterra replicators

Two types, indexed by `Option Unit`, and one type, indexed by `Option Empty`.

* Constant fitnesses `1` and `2`, with the densities `e^s` and `e^{2s}`: at time `0` the
  frequencies are `1/2` and `1/2`, and the mean fitness `3/2` grows at the rate of the variance in
  fitness, `1/4`.
* A frequency-dependent fitness: type `none` has the fitness `p_some`, the frequency of the other
  type, and type `some ()` has fitness `0`. At time `0`, with both densities `1` and their
  Lotka–Volterra velocities `1/2` and `0`, the variance in fitness is `1/16`, but the
  environmental term is `-1/16`, so the mean fitness is stationary: its derivative `0` is not the
  variance. The derivatives at time `0` depend only on the densities and their velocities there,
  which the curve `(1 + s/2, 1)` has.
* One type: the variance in fitness is `0`, whatever the fitness.
-/

namespace DomainsTest.Biology.PopulationGenetics.LotkaVolterraReplicator

open Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)

noncomputable section

/-! ### Constant fitnesses -/

-- The fitnesses `1` and `2`.
def c : Option Unit → ℝ := fun k => k.elim 1 fun _ => 2

-- Exponential growth at the rates `c`.
def Pc : ℝ → Option Unit → ℝ := fun s k => Real.exp (c k * s)

theorem hasDerivAt_Pc (k : Option Unit) :
    HasDerivAt (fun s => Pc s k) (c k * Pc 0 k) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (c k)).exp
  simp only [id, mul_one, mul_zero, Real.exp_zero] at h
  simpa [Pc] using h

-- The mean fitness grows at the rate `Var(c) = 1/4`.
example : HasDerivAt (fun s => meanFitness (fun k => Pc s k / ∑ j, Pc s j) c) (1 / 4) 0 := by
  have h := (hasDerivAt_meanFitness_of_const c Pc 0 (fun k => Real.exp_pos _) hasDerivAt_Pc).1
  convert h using 1
  simp [fitnessVariance, meanFitness, Pc, c, Fintype.sum_option]
  norm_num

/-! ### A frequency-dependent fitness -/

-- Type `none` has the fitness `p_some`, the frequency of type `some ()`; type `some ()` has
-- fitness `0`.
def fd : (Option Unit → ℝ) → Option Unit → ℝ := fun P k =>
  k.elim (P (some ()) / (P none + P (some ()))) fun _ => 0

-- Densities with the Lotka–Volterra velocities `1/2` and `0` at time `0`.
def Pd : ℝ → Option Unit → ℝ := fun s k => k.elim (1 + s / 2) fun _ => 1

theorem sum_Pd (s : ℝ) : ∑ j, Pd s j = 1 + s / 2 + 1 := by
  simp [Pd, Fintype.sum_option]

theorem hasDerivAt_Pd (k : Option Unit) :
    HasDerivAt (fun s => Pd s k) (fd (Pd 0) k * Pd 0 k) 0 := by
  cases k with
  | none =>
    have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    convert h using 1
    · funext s
      simp [Pd]
    · simp only [fd, Pd, Option.elim]
      norm_num
  | some u =>
    simpa [fd, Pd] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

-- The derivatives at time `0` of the fitnesses along the curve: `-1/8` and `0`.
def gd : Option Unit → ℝ := fun k => k.elim (-1 / 8) fun _ => 0

theorem hasDerivAt_fd (k : Option Unit) : HasDerivAt (fun s => fd (Pd s) k) (gd k) 0 := by
  cases k with
  | none =>
    have hden : HasDerivAt (fun s : ℝ => 1 + s / 2 + 1) (1 / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1).add_const 1
    have h := HasDerivAt.div (hasDerivAt_const (0 : ℝ) (1 : ℝ)) hden (by norm_num)
    convert h using 1
    · funext s
      simp [fd, Pd]
    · norm_num [gd]
  | some u =>
    simpa [fd, Pd, gd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

-- The mean fitness is stationary at time `0`, while the variance in fitness is `1/16`.
example :
    HasDerivAt (fun s => meanFitness (fun k => Pd s k / ∑ j, Pd s j) (fd (Pd s))) 0 0 ∧
      fitnessVariance (fun k => Pd 0 k / ∑ j, Pd 0 j) (fd (Pd 0)) = 1 / 16 := by
  obtain ⟨-, -, -, hmean⟩ := lotkaVolterra_replicator_partial_change fd Pd 0
    (fun k => by cases k <;> norm_num [Pd]) hasDerivAt_Pd
  have hvar : fitnessVariance (fun k => Pd 0 k / ∑ j, Pd 0 j) (fd (Pd 0)) = 1 / 16 := by
    simp [fitnessVariance, meanFitness, fd, Pd, Fintype.sum_option]
    norm_num
  refine ⟨?_, hvar⟩
  convert (hmean gd hasDerivAt_fd).1 using 1
  rw [hvar]
  simp [Pd, gd, Fintype.sum_option]
  norm_num

/-! ### One type -/

-- With one type the variance in fitness is `0`.
example (f : (Option Empty → ℝ) → Option Empty → ℝ) (P : ℝ → Option Empty → ℝ) (t : ℝ)
    (hpos : ∀ k, 0 < P t k) (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) :
    fitnessVariance (fun k => P t k / ∑ j, P t j) (f (P t)) = 0 := by
  obtain ⟨hrep, hpartial, -⟩ := lotkaVolterra_replicator_partial_change f P t hpos hP
  rw [← hpartial, Fintype.sum_option, (hrep none).deriv]
  simp only [meanFitness, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    div_self (hpos none).ne', one_mul, sub_self, zero_mul]

end

end DomainsTest.Biology.PopulationGenetics.LotkaVolterraReplicator
