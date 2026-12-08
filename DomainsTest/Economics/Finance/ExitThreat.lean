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

-- Each model has exactly these equilibria, and both are disciplining.
example : uniformModel.IsDisciplining .bad (Iic (1 / 2)) ∧
    ∀ (act : Set ℝ) (sell : Bool → Bool), uniformModel.IsEquilibrium .bad act sell →
      act = Iic (1 / 2) ∧ sell = fun d => d := by
  obtain ⟨-, -, -, -, -, hdisc, huniq⟩ :=
    uniformModel.isEquilibrium_unique_disciplining.1 _ _ eqBad
  exact ⟨hdisc, huniq⟩

example : uniformModel.IsDisciplining .good (Ici (7 / 18)) ∧
    ∀ (act : Set ℝ) (sell : Bool → Bool), uniformModel.IsEquilibrium .good act sell →
      act = Ici (7 / 18) ∧ sell = fun d => !d := by
  obtain ⟨-, -, -, -, -, hdisc, huniq⟩ :=
    uniformModel.isEquilibrium_unique_disciplining.2 _ _ eqGood
  exact ⟨hdisc, huniq⟩

/-! The same law with `β = 1/10`. In Model G, take the profile in which the manager always acts
(`δ̃ ≥ -3/20`) and the large shareholder sells after the action and holds after no action. A sale
has probability `1`, `E_s = 1/2`, and no sale has probability zero. -/

private noncomputable def uniformModelG : ExitModel :=
  { uniformModel with
    β := 1 / 10
    β_pos := by norm_num
    cutoff_lt := by
      show ((1 / 10 / 1 : ℝ) : EReal) < 1
      have : (1 / 10 / 1 : ℝ) < 1 := by norm_num
      exact_mod_cast this }

private theorem Ici_inter_Icc : Ici (-3 / 20 : ℝ) ∩ Icc 0 1 = Icc 0 1 := by
  ext x
  simp only [mem_inter_iff, mem_Ici, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨by linarith [h.1], h⟩⟩

private theorem probG_act : uniformModelG.μ.real (Ici (-3 / 20)) = 1 := by
  change unif.real (Ici (-3 / 20 : ℝ)) = 1
  simp [unif, Measure.real, Measure.restrict_apply measurableSet_Ici, Ici_inter_Icc,
    Real.volume_Icc]

private theorem probG_noact : uniformModelG.μ.real (Ici (-3 / 20))ᶜ = 0 := by
  have h1 := probG_act
  change unif.real (Ici (-3 / 20 : ℝ)) = 1 at h1
  change unif.real (Ici (-3 / 20 : ℝ))ᶜ = 0
  rw [measureReal_compl measurableSet_Ici, probReal_univ, h1, sub_self]

private theorem gainG : ∫ x in Ici (-3 / 20 : ℝ), x ∂uniformModelG.μ = 1 / 2 := by
  change ∫ x in Ici (-3 / 20 : ℝ), x ∂unif = 1 / 2
  rw [unif, Measure.restrict_restrict measurableSet_Ici, Ici_inter_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem saleG : uniformModelG.expectSale (Ici (-3 / 20)) (fun d => d) = 1 / 2 := by
  simp only [ExitModel.expectSale, ExitModel.saleMass, ExitModel.saleProb, ExitModel.actionProb,
    ExitModel.actionGain, probG_act, probG_noact, gainG, ite_true, Bool.false_eq_true, ite_false]
  norm_num

private theorem cutoffG : uniformModelG.cutoff (Ici (-3 / 20)) (fun d => d) = -3 / 20 := by
  have hns : uniformModelG.expectHold (Ici (-3 / 20)) (fun d => d) = 0 := by
    simp [ExitModel.expectHold, ExitModel.saleProb]
  simp only [ExitModel.cutoff, saleG, hns, ExitModel.saleProb, ite_true, Bool.false_eq_true,
    ite_false]
  norm_num [uniformModelG, uniformModel]

-- The manager's condition holds: his cutoff is `-3/20`, so he acts exactly when `δ̃ ≥ -3/20`.
example (δ : ℝ) : δ ∈ Ici (-3 / 20 : ℝ) ↔
    uniformModelG.payoff .good
        (uniformModelG.expectedPrice .good (Ici (-3 / 20)) (fun d => d) false) δ false ≤
      uniformModelG.payoff .good
        (uniformModelG.expectedPrice .good (Ici (-3 / 20)) (fun d => d) true) δ true := by
  rw [uniformModelG.payoff_le_iff_good, cutoffG, mem_Ici]

-- The inequality of her rule holds after the action, where she sells. It holds after no action
-- too, an observation of probability zero, where she holds: so the profile fails only her
-- condition after no action, which convention (1) of `ExitModel.IsEquilibrium` settles, and it is
-- no equilibrium.
example : uniformModelG.valueOn .good (Ici (-3 / 20)) true ≤
      uniformModelG.priceSale .good (Ici (-3 / 20)) (fun d => d) *
        uniformModelG.actionProb (Ici (-3 / 20)) true ∧
    uniformModelG.valueOn .good (Ici (-3 / 20)) false ≤
      uniformModelG.priceSale .good (Ici (-3 / 20)) (fun d => d) *
        uniformModelG.actionProb (Ici (-3 / 20)) false ∧
    ¬ uniformModelG.IsEquilibrium .good (Ici (-3 / 20)) (fun d => d) := by
  have h1 : uniformModelG.valueOn .good (Ici (-3 / 20)) true ≤
      uniformModelG.priceSale .good (Ici (-3 / 20)) (fun d => d) *
        uniformModelG.actionProb (Ici (-3 / 20)) true := by
    simp only [ExitModel.valueOn, ExitModel.priceSale, ExitModel.actionProb,
      ExitModel.actionGain, ExitModel.AgencyProblem.sign, saleG, probG_act, gainG]
    norm_num
  have h0 : uniformModelG.valueOn .good (Ici (-3 / 20)) false ≤
      uniformModelG.priceSale .good (Ici (-3 / 20)) (fun d => d) *
        uniformModelG.actionProb (Ici (-3 / 20)) false := by
    simp only [ExitModel.valueOn, ExitModel.actionProb, ExitModel.actionGain, probG_noact]
    simp
  exact ⟨h1, h0, fun h => absurd ((h.2 false).mpr h0) (by simp)⟩

end Domains.Economics.Finance.ExitThreatTest
