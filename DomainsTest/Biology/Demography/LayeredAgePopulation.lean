/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.LayeredAgePopulation.Branching
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression checks for the two-layer characteristic system and division events -/

open Domains.Biology.Demography.LayeredAgePopulation Finset Matrix MeasureTheory Set
open scoped ENNReal

private noncomputable def twoLayers : Parameters 1 where
  rate j _ := if j = 0 then 4 else 3
  lower j := if j = 0 then 4 else 3
  upper j := if j = 0 then 4 else 3
  offspring j o := if j = 0 then
    match o with | .bothStay | .oneEach => 1 / 2 | .bothAdvance => 0
    else match o with | .bothStay => 1 | _ => 0

private theorem stay0 : stay twoLayers 0 = 3 / 4 := by norm_num [stay, twoLayers]
private theorem stay1 : stay twoLayers 1 = 1 := by norm_num [stay, twoLayers]
private theorem advance0 : advance twoLayers 0 = 1 / 4 := by norm_num [advance, twoLayers]
private theorem advance1 : advance twoLayers 1 = 0 := by norm_num [advance, twoLayers]

-- The mixed division contributes half its probability to each one-daughter probability.
example : stay twoLayers 0 = 3 / 4 ∧ advance twoLayers 0 = 1 / 4 ∧
    stay twoLayers 1 = 1 ∧ advance twoLayers 1 = 0 := ⟨stay0, advance0, stay1, advance1⟩

private theorem rate0 (a : ℝ) (_ha : 0 ≤ a) : twoLayers.rate 0 a = 4 := by norm_num [twoLayers]
private theorem rate1 (a : ℝ) (_ha : 0 ≤ a) : twoLayers.rate 1 a = 3 := by norm_num [twoLayers]

private theorem transform0 : transform twoLayers 0 3 = 4 / 7 := by
  rw [transform_of_const twoLayers 0 rate0 (by norm_num)]
  norm_num

private theorem transform1 : transform twoLayers 1 3 = 1 / 2 := by
  rw [transform_of_const twoLayers 1 rate1 (by norm_num)]
  norm_num

-- The off-diagonal term is inflow from mother 0 into row 1, not its transpose.
example : characteristicMatrix twoLayers 3 0 0 = 1 / 7 ∧
    characteristicMatrix twoLayers 3 0 1 = 0 ∧
    characteristicMatrix twoLayers 3 1 0 = -(2 / 7) ∧
    characteristicMatrix twoLayers 3 1 1 = 0 := by
  norm_num [characteristicMatrix, renewalMatrix, daughterMatrix, Matrix.one_apply,
    transform0, transform1, stay0, stay1, advance0]

example : IsIntrinsicRate twoLayers 0 2 ∧ IsIntrinsicRate twoLayers 1 3 := by
  constructor
  · rw [intrinsic_of_const twoLayers 0 rate0 (by norm_num) (by rw [stay0]; norm_num)]
    norm_num [stay0]
  · rw [intrinsic_of_const twoLayers 1 rate1 (by norm_num) (by rw [stay1]; norm_num)]
    norm_num [stay1]

-- At age one, both ageing and division discount the initial trace of the second layer.
example : modeProfile twoLayers 3 ![0, 2] 1 1 = 2 * Real.exp (-6) := by
  rw [modeProfile, survival_of_const twoLayers 1 rate1 (by norm_num)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  calc
    _ = (2 : ℝ) * (Real.exp (-(3 : ℝ) * 1) * Real.exp (-(3 : ℝ) * 1)) := by ring
    _ = _ := by rw [← Real.exp_add]; norm_num

-- The boundary reads the previous layer's division flux even when the receiving layer is empty.
example : birthBoundary twoLayers (fun j _ a => modeProfile twoLayers 3 ![1, 0] j a) 1 0 =
    2 / 7 := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hFlux (j : Fin 2) :
      (∫ a in Ioi 0, twoLayers.rate j a * modeProfile twoLayers 3 v j a) =
        v j * transform twoLayers j 3 := by
    rw [transform, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by unfold divisionDensity modeProfile; ring
  change birthBoundary twoLayers (fun j _ a => modeProfile twoLayers 3 v j a) 1 0 = _
  simp only [birthBoundary, hFlux]
  change (∑ j : Fin 2, daughterMatrix twoLayers 1 j * (v j * transform twoLayers j 3)) = _
  rw [Fin.sum_univ_two]
  norm_num [daughterMatrix, advance0, stay1, transform0, transform1, v]

-- No daughter jumps two layers, even when the mother has a positive advance probability.
example : daughterMatrix (n := 2)
      ⟨fun _ _ => 1, fun _ => 1, fun _ => 1,
        fun _ o => if o = .oneEach then 1 else 0⟩ 2 0 = 0 := by
  norm_num [daughterMatrix]

-- The leading mean coefficient includes an upstream gain of 2 in this fixture.
example : firstCellFactor twoLayers 3 ![0, 1] 1 =
    2 / (2 * ∫ a in Ioi 0, a * Real.exp (-(3 : ℝ) * a) * divisionDensity twoLayers 1 a) := by
  have h : (univ.filter fun i : Fin 2 => i < 1) = {0} := by
    ext i
    fin_cases i <;> decide
  rw [firstCellFactor, h, Finset.prod_singleton]
  norm_num [advance0, stay0, stay1, transform0]

-- Mixed daughters are sent to different layers; the last layer does not advance.
example : childLayer (0 : Fin 2) .oneEach false = 0 ∧
    childLayer (0 : Fin 2) .oneEach true = 1 ∧ childLayer (1 : Fin 2) .bothAdvance true = 1 := by
  decide

private def initial : Fin 1 → Cell 1 := fun _ => (0, 1)

-- The advancing daughter is born at the mother's division time, with age reset to zero.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Q : Draws twoLayers initial μ) (ω : Ω)
    (h : Q.draw (0, []) ω 0 = (2, DivisionOutcome.oneEach)) :
    atBirth Q ω 0 [true] = (1, 2) ∧ initialAge initial (0, [true]) = 0 := by
  simp [atBirth, initial, h, childLayer, initialAge]

-- The mother keeps her initial age offset and leaves at its division time, not after it.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Q : Draws twoLayers initial μ) (ω : Ω)
    (h : Q.draw (0, []) ω 0 = (2, DivisionOutcome.oneEach)) :
    cellAt Q 1 ω (0, []) = some (0, 2) ∧ cellAt Q 2 ω (0, []) = none := by
  norm_num [cellAt, atBirth, initialAge, initial, h]
