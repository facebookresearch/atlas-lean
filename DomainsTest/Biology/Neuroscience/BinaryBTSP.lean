/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BinaryBTSP

/-! # Tests for the core shared-gate binary synapse model -/

open Domains.Biology.Neuroscience.BinaryBTSP MeasureTheory ProbabilityTheory
open scoped unitInterval

private noncomputable def half : I := ⟨1/2, by constructor <;> norm_num⟩

-- On a present synapse initially off, two active presentations with both gates open give
-- two actual toggles, which cancel. Repeating the input alone is not enough.
example : stored true true (fun _ : Fin 1 => true) (fun _ => true) = false := by decide
example : stored true false (fun _ : Fin 0 => false) (fun _ => true) = false := by decide
example : learn false [false, true, false, true, true] = true := by decide

-- The empty history is meaningful even when 2pq = 1: the gap is then 1, not 0.
example : (theta true (1 * half) 0 : ℝ) - theta false (1 * half) 0 = 1 := by rw [gate_gap]; simp
example (n : ℕ) : (theta true (1 * half) (n+1) : ℝ) - theta false (1 * half) (n+1) = 0 := by
  rw [gate_gap]; norm_num [half]
example (n : ℕ) : (theta true 0 n : ℝ) = 1 ∧ (theta false 0 n : ℝ) = 0 := by norm_num [theta]

-- A fair coin at a present active synapse *after* a certain cue plateau leaves probability 1/2.
-- In the core variant the actual gate is already open and the same zero-initialized synapse is on.
example : (bernoulliMeasure true false half).real {c | learn false [c] = true} = 1/2 ∧
    (theta true half 0 : ℝ) = 1 := by
  have he : {c | learn false [c] = true} = ({true} : Set Bool) := by ext c; cases c <;> decide
  rw [he]; norm_num [theta, half]

-- Start at zero with two active cue coordinates, one other item and the cue gate closed.
-- For independent input bits p = 1/2, a shared gate q = 1/2 and presence w = 1, both synapses
-- are on with probability 1/8; independent synapses with the same marginals would give 1/16.
private theorem both_on : (otherLaw 1 2 half half 1).real
    {z | (1 : ℝ) < replay false z.1 z.2} = 1/8 := by
  rw [firing_fixed_cue]
  have hs (t : I) : (binomial 2 t).real {c : ℕ | (1 : ℝ) < c} = (t : ℝ)^2 := by
    have h : (binomial 2 t).real {c : ℕ | (1 : ℝ) < c} = (binomial 2 t).real {2} := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      have hId : HasLaw id (binomial 2 t) (binomial 2 t) :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      filter_upwards [ae_le_of_hasLaw_binomial hId] with c hc
      change ((1 : ℝ) < c) ↔ c = 2
      change c ≤ 2 at hc
      exact_mod_cast (show 1 < c ↔ c = 2 by omega)
    rw [h, binomial_real_self]
  simp_rw [hs]
  rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
  norm_num [binomial_real_singleton, theta, half]

example : (otherLaw 1 2 half half 1).real {z | (1 : ℝ) < replay false z.1 z.2} ≠
    (theta false (half * half) 1 : ℝ)^2 := by
  rw [both_on]; norm_num [theta, half]

-- Conditioning on a gate that never opens, or more open gates than items, is not an observation.
example (p w : I) : (sampleLaw 1 2 p 0 w).real {z | z.1 = true ∧ gateCount z.2.1 = 0} = 0 := by
  rw [observed_mass]; simp
example (p q w : I) : (sampleLaw 1 2 p q w).real {z | z.1 = false ∧ gateCount z.2.1 = 2} = 0 := by
  rw [observed_mass]; norm_num [binomial_real_singleton]

-- The empty cue, saturated strict threshold and negative threshold have pointwise answers.
example {n : ℕ} (g : Fin n → Bool) (x : Fin 0 → Bool × (Fin n → Bool)) : replay true g x = 0 :=
  Nat.eq_zero_of_le_zero (replay_le ..)
example {n d : ℕ} (g : Fin n → Bool) (x : Fin d → Bool × (Fin n → Bool)) :
    ¬ (d : ℝ) < replay true g x := by exact_mod_cast not_lt.mpr (replay_le true g x)
example {n d : ℕ} (g : Fin n → Bool) (x : Fin d → Bool × (Fin n → Bool)) :
    (-1 : ℝ) < replay false g x := lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)

example {n d : ℕ} (b : Bool) (g : Fin n → Bool) (x : Fin d → Bool × (Fin n → Bool))
    {v : ℝ} (hv : 0 ≤ v) : v < (replay b g x : ℝ) ↔ ⌊v⌋₊ + 1 ≤ replay b g x :=
  (Nat.floor_lt hv).symm

-- All four laws supply their probability instances to an ordinary importer.
example (n d : ℕ) (p q w : I) :
    (columns n d p w).real Set.univ = 1 ∧ (otherLaw n d p q w).real Set.univ = 1 ∧
    (sampleLaw n d p q w).real Set.univ = 1 ∧ (coordinateLaw n p q w).real Set.univ = 1 := by
  simp

-- At the second of two active coordinates, observe an open cue gate and a present mask.
-- With independent fair masks, input bits and shared gates, one other item flips it off with
-- probability 1/4. This is a conditional probability in the *full* two-coordinate space.
example : (cond (sampleLaw 1 2 half half half) {z | z.1 = true ∧ (z.2.2 1).1 = true}).real
    {z | stored z.1 (z.2.2 1).1 z.2.1 (z.2.2 1).2 = true} = 3/4 := by
  rw [present_conditional_sampleLaw]
  · norm_num [theta, half]
  · norm_num [half]

-- Without any other items, an open cue gate leaves a present cue synapse on. No conditioning
-- on the (empty) other-gate vector is needed. The observed cue gate and mask have positive mass.
example : (cond (sampleLaw 0 1 half half 1) {z | z.1 = true ∧ (z.2.2 0).1 = true}).real
    {z | stored z.1 (z.2.2 0).1 z.2.1 (z.2.2 0).2 = true} = 1 := by
  rw [present_conditional_sampleLaw]
  · norm_num [theta]
  · norm_num [half]
