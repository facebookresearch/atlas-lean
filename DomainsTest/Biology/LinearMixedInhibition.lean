/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.LinearMixedInhibition
import Mathlib.Tactic.NormNum

/-!
# Tests for the linear mixed-inhibition rate law

Concrete instances of `linearMixedRate_spec` with `V = 2`, `Km = 1`, `s = 2`, `i = 1`:
the predominantly competitive (`Kic = 2 < 5 = Kiu`), predominantly uncompetitive
(`Kic = 5 > 2 = Kiu`), pure noncompetitive (`Kic = Kiu = 3`) and no-inhibition
(`Kic = Kiu = ∞`) cases, with closed-form rates, apparent constants, the
Michaelis–Menten reduction and the subdivision of mixed inhibition.
-/

open WantedExt.Biology.LinearMixedInhibitionWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)
open scoped ENNReal

namespace DomainsTest.Biology.LinearMixedInhibition

/-- Predominantly competitive inhibition with `Kic = 2 < 5 = Kiu` is mixed, and the rate
at `V = 2`, `Km = 1`, `s = 2`, `i = 1` is `4 / (3 / 2 + 12 / 5) = 40 / 39`. -/
example : IsPredominantlyCompetitive (2 : ℝ≥0∞) 5 ∧ IsMixed (2 : ℝ≥0∞) 5 ∧
    linearMixedRate 2 1 2 5 2 1 = 40 / 39 := by
  have hpc : IsPredominantlyCompetitive (2 : ℝ≥0∞) 5 := ⟨by norm_num, by simp⟩
  obtain ⟨_, hrat, hdef, _, _, _, _, _, _, hsub, _⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (2 : ℝ≥0∞) (5 : ℝ≥0∞) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  have r2 := hrat (2 : ℝ≥0∞) (by norm_num) (by simp)
  have r5 := hrat (5 : ℝ≥0∞) (by norm_num) (by simp)
  refine ⟨hpc, hsub.mpr (Or.inl hpc), ?_⟩
  rw [hdef, r2, r5]
  simp only [ENNReal.toReal_ofNat]
  norm_num

/-- Predominantly uncompetitive inhibition with `Kic = 5 > 2 = Kiu` is mixed; at `V = 2`,
`Km = 1`, `s = 2`, `i = 1` the rate is `20 / 21`, the Michaelis–Menten reduction with
apparent constants `4 / 3` and `4 / 5`. -/
example : IsPredominantlyUncompetitive (5 : ℝ≥0∞) 2 ∧ IsMixed (5 : ℝ≥0∞) 2 ∧
    linearMixedRate 2 1 5 2 2 1 = 20 / 21 ∧
    linearMixedRate 2 1 5 2 2 1 = mmRate (4 / 3) (4 / 5) 2 := by
  have hpu : IsPredominantlyUncompetitive (5 : ℝ≥0∞) 2 := ⟨by norm_num, by simp⟩
  obtain ⟨_, hrat, hdef, _, _, _, hmm, _, _, hsub, _⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (5 : ℝ≥0∞) (2 : ℝ≥0∞) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  have r5 := hrat (5 : ℝ≥0∞) (by norm_num) (by simp)
  have r2 := hrat (2 : ℝ≥0∞) (by norm_num) (by simp)
  have hV : apparentV (2 : ℝ) (2 : ℝ≥0∞) (1 : ℝ) = 4 / 3 := by
    simp only [apparentV, inhibitorFactor]
    rw [r2]
    simp only [ENNReal.toReal_ofNat]
    norm_num
  have hK : apparentKm (1 : ℝ) (5 : ℝ≥0∞) (2 : ℝ≥0∞) (1 : ℝ) = 4 / 5 := by
    simp only [apparentKm, inhibitorFactor]
    rw [r5, r2]
    simp only [ENNReal.toReal_ofNat]
    norm_num
  refine ⟨hpu, hsub.mpr (Or.inr (Or.inr hpu)), ?_, ?_⟩
  · rw [hdef, r5, r2]
    simp only [ENNReal.toReal_ofNat]
    norm_num
  · rw [hmm, hV, hK]

/-- Pure noncompetitive inhibition with `Kic = Kiu = 3` is mixed by the inclusion, and the
rate at `V = 2`, `Km = 1`, `s = 2`, `i = 1` is `4 / 4 = 1`. -/
example : IsPureNoncompetitive (3 : ℝ≥0∞) 3 ∧ IsMixed (3 : ℝ≥0∞) 3 ∧
    linearMixedRate 2 1 3 3 2 1 = 1 := by
  have hpn : IsPureNoncompetitive (3 : ℝ≥0∞) 3 := ⟨rfl, by simp⟩
  obtain ⟨_, hrat, hdef, _, _, _, _, _, hsub0, _, _⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (3 : ℝ≥0∞) (3 : ℝ≥0∞) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  have r3 := hrat (3 : ℝ≥0∞) (by norm_num) (by simp)
  refine ⟨hpn, hsub0 hpn, ?_⟩
  rw [hdef, r3]
  simp only [ENNReal.toReal_ofNat]
  norm_num

/-- With no inhibition (`Kic = Kiu = ∞`), the inhibitor ratio at `∞` vanishes and the rate
at `V = 2`, `Km = 1`, `s = 2`, `i = 1` is the Michaelis–Menten rate `4 / 3`. -/
example : inhibitorRatio ⊤ (1 : ℝ) = 0 ∧
    linearMixedRate 2 1 ⊤ ⊤ 2 1 = mmRate 2 1 2 ∧
    mmRate (2 : ℝ) (1 : ℝ) (2 : ℝ) = 4 / 3 := by
  obtain ⟨htop, _, _, _, _, _, _, _, _, _, hno⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (⊤ : ℝ≥0∞) (⊤ : ℝ≥0∞) (by norm_num) (by norm_num)
      (by simp) (by simp) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  refine ⟨htop, hno ⟨rfl, rfl⟩, ?_⟩
  norm_num [mmRate]

/-- The apparent-constant ratio at `V = 2`, `Km = 1`, `Kic = 2`, `Kiu = 5`, `i = 1` is
`(V / Km) / (1 + i / Kic) = 2 / (3 / 2) = 4 / 3`. -/
example : apparentV (2 : ℝ) (5 : ℝ≥0∞) (1 : ℝ) /
    apparentKm (1 : ℝ) (2 : ℝ≥0∞) (5 : ℝ≥0∞) (1 : ℝ) = 4 / 3 := by
  obtain ⟨_, hrat, _, _, _, _, _, hratio, _, _, _⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (2 : ℝ≥0∞) (5 : ℝ≥0∞) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  have r2 := hrat (2 : ℝ≥0∞) (by norm_num) (by simp)
  rw [hratio]
  simp only [inhibitorFactor]
  rw [r2]
  simp only [ENNReal.toReal_ofNat]
  norm_num

/-- Mixed inhibition with `Kic = 2` and `Kiu = 5` falls in one of the three subcases. -/
example : IsPredominantlyCompetitive (2 : ℝ≥0∞) 5 ∨
    IsPureNoncompetitive (2 : ℝ≥0∞) 5 ∨ IsPredominantlyUncompetitive (2 : ℝ≥0∞) 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsub, _⟩ :=
    linearMixedRate_spec (2 : ℝ) (1 : ℝ) (2 : ℝ≥0∞) (5 : ℝ≥0∞) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  exact hsub.mp ⟨by simp, by simp⟩

end DomainsTest.Biology.LinearMixedInhibition
