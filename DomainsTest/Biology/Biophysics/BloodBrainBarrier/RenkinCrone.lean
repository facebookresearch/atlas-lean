/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.BloodBrainBarrier.RenkinCrone
import Mathlib.Tactic.NormNum

/-! Tests for the Renkin–Crone model with plasma protein binding: values of the free fraction and
of the brain uptake index, a transit with a given inflow concentration and its profile and
extraction fraction, the exact binding equilibrium, and clauses of `renkin_crone_extraction` on
concrete values. -/

open Real

open Domains.Biology.Biophysics.BloodBrainBarrier

/-- One site with `K_D = A = 1`: half of the solute is free. -/
example : freeFraction 1 1 1 = 1 / 2 := by norm_num [freeFraction]

/-- Two sites with `K_D = 4` and `A = 2`: `K_D / n = 2` and `f = 2 / 4`. -/
example : freeFraction 2 4 2 = 1 / 2 := by norm_num [freeFraction]

/-- More protein binds more of the solute: `A = 9` with one site and `K_D = 1` leaves a tenth
free. -/
example : freeFraction 1 1 9 = 1 / 10 := by norm_num [freeFraction]

/-- Without protein the solute is all free. -/
example : freeFraction 3 5 0 = 1 := by norm_num [freeFraction]

/-- Brain ratio `3 / 6` over injectate ratio `1 / 4`. -/
example : brainUptakeIndex 3 6 1 4 = 2 := by norm_num [brainUptakeIndex]

/-- With `F = 1`, `PS = 2`, `L = 1`, one site and `K_D = A = 1`, so that `f = 1 / 2`, a transit
with inflow concentration `2` exists, and its extraction fraction is `1 - e^{-1}`. -/
example :
    ∃ T : CapillaryTransit 1 2 1 1 1 1, T.free 0 + T.bound 0 = 2 ∧ T.extraction = 1 - exp (-1) := by
  obtain ⟨T, hT⟩ :=
    CapillaryTransit.exists_inflow_eq (PS := 2) one_pos one_pos one_pos one_pos zero_le_one 2
  refine ⟨T, hT, ?_⟩
  rw [T.extraction_eq one_pos one_pos one_pos one_pos zero_le_one (by rw [hT]; norm_num)]
  norm_num [freeFraction]

/-- For the same parameters, half of the solute is free at the middle of the capillary, where the
total concentration is `C 0 e^{-1/2}`. -/
example (T : CapillaryTransit 1 2 1 1 1 1) :
    T.free (1 / 2) = (T.free (1 / 2) + T.bound (1 / 2)) / 2 ∧
      T.free (1 / 2) + T.bound (1 / 2) = (T.free 0 + T.bound 0) * exp (-(1 / 2)) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · have h := T.free_eq one_pos one_pos zero_le_one hx
    norm_num [freeFraction] at h
    linarith
  · rw [T.total_eq one_pos one_pos one_pos one_pos zero_le_one hx]
    norm_num [freeFraction]

/-- The exact equilibrium with one site, `K_D = 1`, `A = 2`, free solute `1` and bound solute `1`
(`K_D b = (n A - b) u`): the free fraction `1 / 2` is that of the unoccupied protein `A - b = 1`. -/
example : (1 : ℝ) / (1 + 1) = freeFraction 1 1 (2 - 1) := by
  convert free_div_total_eq_freeFraction (n := 1) (KD := 1) (A := 2) (u := 1) (b := 1) one_pos
    one_pos one_pos zero_le_one (by norm_num) (by norm_num) using 3
  norm_num

/-- Without binding the free fraction is `1`, by clause 2 of `renkin_crone_extraction`. -/
example : freeFraction 2 3 0 = 1 :=
  (renkin_crone_extraction.{0}.2.1 1 1 1 3 2 one_pos one_pos two_pos (by norm_num)).1

/-- Clause 6 of `renkin_crone_extraction`: a tenth of each injectate reaches the brain, and the
brain takes up `3 / 10` of the test solute and `6 / 10` of the reference that reach it; the
brain uptake index `1 / 2` gives back `E_test = (1 / 2) (6 / 10)`. -/
example : (3 / 10 : ℝ) = brainUptakeIndex (3 / 10 * (1 / 10 * 1)) (6 / 10 * (1 / 10 * 1)) 1 1 *
    (6 / 10) :=
  renkin_crone_extraction.{0}.2.2.2.2.2.1 _ _ _ _ _ _ _ (by norm_num) (by norm_num) one_ne_zero
    one_ne_zero rfl rfl
