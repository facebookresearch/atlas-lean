/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.ExitThreat
import MathlibExt.MeasureTheory.Measure.LebesgueIntervalSupport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the exit model with an informed large shareholder

The model with `δ̃` uniform on `[0, 1]`, `θ = 1/2`, `ω₁ = ω₂ = 1` and `β = 7/12`. Without the large
shareholder the manager acts below `7/12` in Model B and above it in Model G. With her, Model B
has the equilibrium cutoff `1/2` and Model G the equilibrium cutoff `7/18`, and these are their
only equilibria: both hypotheses of the interior-cutoff theorem are met, and its conclusions
hold, `7/18 < 1/2 < 7/12`. -/

open MeasureTheory Set

namespace Domains.Economics.Finance.ExitThreatTest

open Domains.Economics.Finance

-- The uniform law on `[0, 1]`.
private noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unif :=
  ⟨by simp [unif, Real.volume_Icc]⟩

private theorem unif_real_Iio {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : unif.real (Iio c) = c := by
  have : Iio c ∩ Icc 0 1 = Ico 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hxc, hx0, -⟩
      exact ⟨hx0, hxc⟩
    · rintro ⟨hx0, hxc⟩
      exact ⟨hxc, hx0, by linarith⟩
  simp [unif, Measure.real, Measure.restrict_apply measurableSet_Iio, this, Real.volume_Ico, h0]

private theorem unif_real_Ici {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : unif.real (Ici c) = 1 - c := by
  have : Ici c ∩ Icc 0 1 = Icc c 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨hcx, -, hx1⟩
      exact ⟨hcx, hx1⟩
    · rintro ⟨hcx, hx1⟩
      exact ⟨hcx, by linarith, hx1⟩
  simp [unif, Measure.real, Measure.restrict_apply measurableSet_Ici, this, Real.volume_Icc,
    sub_nonneg.mpr h1]

private theorem unif_integral_Iic {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ x in Iic c, x ∂unif = c ^ 2 / 2 := by
  have : Iic c ∩ Icc 0 1 = Icc 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hxc, hx0, -⟩
      exact ⟨hx0, hxc⟩
    · rintro ⟨hx0, hxc⟩
      exact ⟨hxc, hx0, by linarith⟩
  rw [unif, Measure.restrict_restrict measurableSet_Iic, this, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0, integral_id]
  ring

private theorem unif_integral_Ici {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ x in Ici c, x ∂unif = (1 - c ^ 2) / 2 := by
  have : Ici c ∩ Icc 0 1 = Icc c 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨hcx, -, hx1⟩
      exact ⟨hcx, hx1⟩
    · rintro ⟨hcx, hx1⟩
      exact ⟨hcx, by linarith, hx1⟩
  rw [unif, Measure.restrict_restrict measurableSet_Ici, this, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1, integral_id]
  ring

-- The exit model with `δ̃` uniform on `[0, 1]`, `θ = 1/2`, `ω₁ = ω₂ = 1` and `β = 7/12`.
private noncomputable def uniformModel : ExitModel where
  ν := 10
  β := 7 / 12
  ω₁ := 1
  ω₂ := 1
  θ := 1 / 2
  μ := unif
  δbar := 1
  β_pos := by norm_num
  ω₁_pos := by norm_num
  ω₂_pos := by norm_num
  θ_pos := by norm_num
  θ_lt_one := by norm_num
  isProbabilityMeasure := inferInstance
  nullSingleton := inferInstance
  support_eq := by
    rw [MathlibExt.MeasureTheory.support_volume_restrict_Icc zero_lt_one]
    ext x
    exact ⟨fun ⟨h0, h1⟩ => ⟨h0, by exact_mod_cast h1⟩, fun ⟨h0, h1⟩ => ⟨h0, by exact_mod_cast h1⟩⟩
  integrable := continuous_id.integrableOn_Icc
  cutoff_lt := by
    have : (7 / 12 / 1 : ℝ) < 1 := by norm_num
    exact_mod_cast this

-- Without the large shareholder the manager acts exactly below `β / ω₂ = 7/12` in Model B, and
-- exactly above it in Model G.
example : uniformModel.IsBenchmarkEquilibrium .bad (Iic (7 / 12)) := by
  rw [uniformModel.isBenchmarkEquilibrium_iff.1]
  norm_num [uniformModel]

example : uniformModel.IsBenchmarkEquilibrium .good (Ici (7 / 12)) := by
  rw [uniformModel.isBenchmarkEquilibrium_iff.2]
  norm_num [uniformModel]

example : ¬ uniformModel.IsBenchmarkEquilibrium .bad (Iic (1 / 2)) := by
  rw [uniformModel.isBenchmarkEquilibrium_iff.1, Iic_inj]
  norm_num [uniformModel]

-- The benchmark strategy itself is not disciplining: its agency cost is not below its own.
example : ¬ uniformModel.IsDisciplining .bad (Iic (7 / 12)) := by
  rw [uniformModel.isDisciplining_bad_iff]
  norm_num [uniformModel]

-- `E_s(1/2) = (1/8) / (1/2 + 1/4) = 1/6`, so `7/12 - (1/2) (1/6) - 1/2 = 0`: `1/2` solves the
-- cutoff equation of Model B.
private theorem gapBad_half : uniformModel.cutoffGapBad (1 / 2) = 0 := by
  have hI : ∫ x in Iic (1 / 2 : ℝ), x ∂uniformModel.μ = 1 / 8 := by
    rw [show uniformModel.μ = unif from rfl, unif_integral_Iic (by norm_num) (by norm_num)]
    norm_num
  have hF : uniformModel.μ.real (Iio (1 / 2 : ℝ)) = 1 / 2 :=
    unif_real_Iio (by norm_num) (by norm_num)
  simp only [ExitModel.cutoffGapBad, ExitModel.cutoffSaleBad, hI, hF]
  norm_num [uniformModel]

-- `E_ns(7/18) = 25/36` and `E_s(7/18) = 11/36`, so `-7/12 + (1/2) (14/36) + 7/18 = 0`: `7/18`
-- solves the cutoff equation of Model G.
private theorem gapGood_seven_eighteenths : uniformModel.cutoffGapGood (7 / 18) = 0 := by
  have hI : ∫ x in Ici (7 / 18 : ℝ), x ∂uniformModel.μ = 275 / 648 := by
    rw [show uniformModel.μ = unif from rfl, unif_integral_Ici (by norm_num) (by norm_num)]
    norm_num
  have hF : uniformModel.μ.real (Iio (7 / 18 : ℝ)) = 7 / 18 :=
    unif_real_Iio (by norm_num) (by norm_num)
  have hC : uniformModel.μ.real (Ici (7 / 18 : ℝ)) = 11 / 18 := by
    rw [show uniformModel.μ = unif from rfl, unif_real_Ici (by norm_num) (by norm_num)]
    norm_num
  simp only [ExitModel.cutoffGapGood, ExitModel.cutoffHoldGood, ExitModel.cutoffSaleGood, hI,
    hF, hC]
  norm_num [uniformModel]

private theorem half_lt_δbar : ((1 / 2 : ℝ) : EReal) < uniformModel.δbar := by
  show ((1 / 2 : ℝ) : EReal) < 1
  have : (1 / 2 : ℝ) < 1 := by norm_num
  exact_mod_cast this

private theorem seven_eighteenths_lt_δbar : ((7 / 18 : ℝ) : EReal) < uniformModel.δbar := by
  show ((7 / 18 : ℝ) : EReal) < 1
  have : (7 / 18 : ℝ) < 1 := by norm_num
  exact_mod_cast this

-- Model B has an equilibrium with cutoff `1/2`, in which the large shareholder sells exactly when
-- the manager acts.
private theorem eqBad : uniformModel.IsEquilibrium .bad (Iic (1 / 2)) (fun d => d) :=
  uniformModel.isEquilibrium_bad_of_cutoffGap half_lt_δbar gapBad_half

-- Model G has an equilibrium with cutoff `7/18`, in which the large shareholder sells exactly
-- when the manager does not act.
private theorem eqGood : uniformModel.IsEquilibrium .good (Ici (7 / 18)) (fun d => !d) :=
  uniformModel.isEquilibrium_good_of_cutoffGap seven_eighteenths_lt_δbar gapGood_seven_eighteenths

-- The interior-cutoff theorem applies to both equilibria: the cutoffs are below
-- `β / ω₂ = 7/12`, the Model B equilibrium is disciplining, and `7/18 < 1/2`.
example : (1 / 2 : ℝ) < uniformModel.β / uniformModel.ω₂ ∧
    uniformModel.IsDisciplining .bad (Iic (1 / 2)) ∧
    (7 / 18 : ℝ) < uniformModel.β / uniformModel.ω₂ ∧ (7 / 18 : ℝ) < 1 / 2 := by
  obtain ⟨hB, -, hG, -, hcmp⟩ := uniformModel.interior_cutoffs
  obtain ⟨-, -, -, -, hltB, hdisc⟩ := hB _ _ half_lt_δbar eqBad
  obtain ⟨-, -, -, -, hltG⟩ := hG _ _ seven_eighteenths_lt_δbar eqGood
  exact ⟨hltB, hdisc, hltG,
    hcmp _ _ seven_eighteenths_lt_δbar gapBad_half gapGood_seven_eighteenths⟩

-- The market's expectations after a sale in the Model B equilibrium: `E_s = 1/6`, `E_ns = 0`.
example : uniformModel.expectSale (Iic (1 / 2)) (fun d => d) = 1 / 6 ∧
    uniformModel.expectHold (Iic (1 / 2)) (fun d => d) = 0 := by
  obtain ⟨hB, -⟩ := uniformModel.interior_cutoffs
  obtain ⟨-, hEs, hEns, -⟩ := hB _ _ half_lt_δbar eqBad
  refine ⟨?_, hEns⟩
  have hI : ∫ x in Iic (1 / 2 : ℝ), x ∂uniformModel.μ = 1 / 8 := by
    rw [show uniformModel.μ = unif from rfl, unif_integral_Iic (by norm_num) (by norm_num)]
    norm_num
  have hF : uniformModel.μ.real (Iio (1 / 2 : ℝ)) = 1 / 2 :=
    unif_real_Iio (by norm_num) (by norm_num)
  rw [hEs, ExitModel.cutoffSaleBad, hI, hF]
  norm_num [uniformModel]

-- In the Model G equilibrium the manager is disciplined too.
example : uniformModel.IsDisciplining .good (Ici (7 / 18)) :=
  uniformModel.isDisciplining_good_Ici (by norm_num) (by norm_num [uniformModel])

-- A rule under which the large shareholder always sells is no equilibrium with the cutoff `1/2`
-- in Model B: she must hold when the manager does not act.
example : ¬ uniformModel.IsEquilibrium .bad (Iic (1 / 2)) (fun _ => true) := fun h =>
  absurd (uniformModel.isEquilibrium_bad_Iic half_lt_δbar h).2.2 (by simp)

-- No real other than `1/2` solves the cutoff equation of Model B.
example (x : ℝ) (hx : uniformModel.cutoffGapBad x = 0) : x = 1 / 2 :=
  uniformModel.interior_cutoffs.2.1 x _ hx gapBad_half

-- No real below `δ̄ = 1` other than `7/18` solves the cutoff equation of Model G.
example (x : ℝ) (hx1 : (x : EReal) < uniformModel.δbar) (hx : uniformModel.cutoffGapGood x = 0) :
    x = 7 / 18 :=
  uniformModel.interior_cutoffs.2.2.2.1 x _ hx1 seven_eighteenths_lt_δbar hx
    gapGood_seven_eighteenths

-- Each model has exactly these equilibria.
example (act : Set ℝ) (sell : Bool → Bool) (h : uniformModel.IsEquilibrium .bad act sell) :
    act = Iic (1 / 2) ∧ sell = fun d => d :=
  uniformModel.isEquilibrium_bad_unique h eqBad

example (act : Set ℝ) (sell : Bool → Bool) (h : uniformModel.IsEquilibrium .good act sell) :
    act = Ici (7 / 18) ∧ sell = fun d => !d :=
  uniformModel.isEquilibrium_good_unique h eqGood

-- The Model G profile in which the manager always acts, the large shareholder sells after the
-- action and holds after no action is no equilibrium: she must sell after no action, which has
-- probability zero.
example : ¬ uniformModel.IsEquilibrium .good (Ici (-3 / 20)) (fun d => d) := fun h =>
  absurd ((uniformModel.isEquilibrium_good_Ici (by
    show ((-3 / 20 : ℝ) : EReal) < 1
    have : (-3 / 20 : ℝ) < 1 := by norm_num
    exact_mod_cast this) h).2.1) (by simp)

end Domains.Economics.Finance.ExitThreatTest
