/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.LinearMixedInhibition

/-!
# Tests for the linear mixed-inhibition rate law

The spec evaluated at `V = 2`, `Km = 1`, `s = 3`, `i = 1`: the mixed case `Kic = 1`, `Kiu = 2`
is predominantly competitive; equal constants are pure noncompetitive, hence mixed;
`Kic = 2`, `Kiu = 1` is predominantly uncompetitive; two infinite constants give the
uninhibited Michaelis–Menten rate `3/2`. The inhibitor ratio is `1/2` at `K = 2` and `0` at
`∞`; the apparent limiting rate is `4/3`; the defining quotient, the Michaelis–Menten form,
the apparent efficiency, and the positivity of the denominator and the apparent constants hold
on the mixed instance.
-/

open WantedExt.Biology.LinearMixedInhibitionWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace DomainsTest.Biology.LinearMixedInhibition

/-- On `Kic = 1`, `Kiu = 2` the inhibition is mixed and predominantly competitive. -/
example : IsMixed (ENNReal.ofReal 1) (ENNReal.ofReal 2) ∧
    IsPredominantlyCompetitive (ENNReal.ofReal 1) (ENNReal.ofReal 2) := by
  have hq : (0:ℝ) < 2 := by norm_num
  have hpq : (1:ℝ) < 2 := by norm_num
  have hlt : ENNReal.ofReal 1 < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff hq).mpr hpq
  exact ⟨⟨lt_trans hlt ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
    ⟨hlt, ENNReal.ofReal_lt_top⟩⟩

/-- The spec's subdivision gives mixed inhibition from the predominantly competitive case. -/
example : IsMixed (ENNReal.ofReal 1) (ENNReal.ofReal 2) := by
  have hq : (0:ℝ) < 2 := by norm_num
  have hpq : (1:ℝ) < 2 := by norm_num
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr hq
  obtain ⟨-, -, -, -, -, -, -, -, -, hMixedIff, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact hMixedIff.mpr (Or.inl ⟨(ENNReal.ofReal_lt_ofReal_iff hq).mpr hpq,
    ENNReal.ofReal_lt_top⟩)

/-- Equal finite constants are pure noncompetitive, hence mixed by the spec. -/
example : IsMixed (ENNReal.ofReal 3) (ENNReal.ofReal 3) := by
  have hK : 0 < ENNReal.ofReal 3 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, hPureMixed, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hK hK 3 1 (by norm_num) (by norm_num)
  exact hPureMixed ⟨rfl, ENNReal.ofReal_lt_top⟩

/-- On `Kic = 2`, `Kiu = 1` the inhibition is predominantly uncompetitive, hence mixed. -/
example : IsPredominantlyUncompetitive (ENNReal.ofReal 2) (ENNReal.ofReal 1) ∧
    IsMixed (ENNReal.ofReal 2) (ENNReal.ofReal 1) := by
  have hq : (0:ℝ) < 2 := by norm_num
  have hpq : (1:ℝ) < 2 := by norm_num
  have hlt : ENNReal.ofReal 1 < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff hq).mpr hpq
  have hKic : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr hq
  have hKiu : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, -, hMixedIff, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact ⟨⟨hlt, ENNReal.ofReal_lt_top⟩,
    hMixedIff.mpr (Or.inr (Or.inr ⟨hlt, ENNReal.ofReal_lt_top⟩))⟩

/-- With both constants infinite there is no inhibition: the rate is Michaelis–Menten. -/
example : linearMixedRate 2 1 ⊤ ⊤ 3 1 = mmRate 2 1 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hNoInhib⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos ENNReal.zero_lt_top
      ENNReal.zero_lt_top 3 1 (by norm_num) (by norm_num)
  exact hNoInhib ⟨rfl, rfl⟩

/-- The uninhibited rate at `V = 2`, `Km = 1`, `s = 3` is `3/2`. -/
example : linearMixedRate 2 1 ⊤ ⊤ 3 1 = 3 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hNoInhib⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos ENNReal.zero_lt_top
      ENNReal.zero_lt_top 3 1 (by norm_num) (by norm_num)
  rw [hNoInhib ⟨rfl, rfl⟩]
  norm_num [mmRate]

/-- At fixed `i` the mixed rate is Michaelis–Menten in `s` with the apparent constants. -/
example : linearMixedRate 2 1 (ENNReal.ofReal 1) (ENNReal.ofReal 2) 3 1 =
    mmRate (apparentV 2 (ENNReal.ofReal 2) 1)
      (apparentKm 1 (ENNReal.ofReal 1) (ENNReal.ofReal 2) 1) 3 := by
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, -, -, -, hMM, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact hMM

/-- The rate unfolds to its defining quotient on the mixed instance. -/
example : linearMixedRate 2 1 (ENNReal.ofReal 1) (ENNReal.ofReal 2) 3 1 =
    2 * 3 / (1 * (1 + inhibitorRatio (ENNReal.ofReal 1) 1) +
      3 * (1 + inhibitorRatio (ENNReal.ofReal 2) 1)) := by
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, hDef, -, -, -, -, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact hDef

/-- The apparent limiting rate at `V = 2`, `Kiu = 2`, `i = 1` is `4/3`. -/
example : apparentV 2 (ENNReal.ofReal 2) 1 = 4 / 3 := by
  have h2 : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  unfold apparentV inhibitorFactor inhibitorRatio
  rw [ENNReal.toReal_inv, h2]
  norm_num

/-- The finite-constant ratio `i/K` at `K = 2`, `i = 1` is `1/2`. -/
example : inhibitorRatio (ENNReal.ofReal 2) 1 = 1 / 2 := by
  have hK : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  have h2 : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  obtain ⟨-, hFin, -, -, -, -, -, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hK hK 3 1 (by norm_num) (by norm_num)
  rw [hFin _ hK ENNReal.ofReal_lt_top, h2]

/-- The ratio vanishes for an infinite constant. -/
example : inhibitorRatio ⊤ 1 = 0 := by
  obtain ⟨hTop, -, -, -, -, -, -, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos ENNReal.zero_lt_top
      ENNReal.zero_lt_top 3 1 (by norm_num) (by norm_num)
  exact hTop

/-- The apparent efficiency on the mixed instance. -/
example : apparentV 2 (ENNReal.ofReal 2) 1 /
    apparentKm 1 (ENNReal.ofReal 1) (ENNReal.ofReal 2) 1 =
    (2 / 1) / inhibitorFactor (ENNReal.ofReal 1) 1 := by
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, hRatio, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact hRatio

/-- The denominator is positive on the mixed instance. -/
example : 0 < 1 * inhibitorFactor (ENNReal.ofReal 1) 1 +
    3 * inhibitorFactor (ENNReal.ofReal 2) 1 := by
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, hDen, -, -, -, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact hDen

/-- The apparent constants are positive on the mixed instance. -/
example : 0 < apparentV 2 (ENNReal.ofReal 2) 1 ∧
    0 < apparentKm 1 (ENNReal.ofReal 1) (ENNReal.ofReal 2) 1 := by
  have hKic : 0 < ENNReal.ofReal 1 := ENNReal.ofReal_pos.mpr (by norm_num)
  have hKiu : 0 < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨-, -, -, -, hAV, hAKm, -, -, -, -, -⟩ :=
    linearMixedRate_spec 2 1 _ _ two_pos one_pos hKic hKiu 3 1 (by norm_num) (by norm_num)
  exact ⟨hAV, hAKm⟩

end DomainsTest.Biology.LinearMixedInhibition
