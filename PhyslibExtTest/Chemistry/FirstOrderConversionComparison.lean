/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FirstOrderConversionComparison
import PhyslibExt.Chemistry.Kinetics.RateLaws
import Mathlib.Tactic.NormNum

/-!
# Tests for first-order conversion: plug flow versus a stirred tank

Concrete corollaries of
`Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison` at unit
rate, feed, volume and flow with the batch profile `Chemistry.Kinetics.firstOrderSol`,
at zero rate with the constant unit profile, at rate 1, feed 3, volume 2 and flow 1
(`Da = 2`) with the batch profile `Chemistry.Kinetics.firstOrderSol 3 1`, at rate 1,
feed 1, volume 1 and flow 2 (`τ = 1 / 2`, `Da = 1 / 2`) with the rescaled profile
`fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)`, plus the
Damköhler inequality at the degenerate `d = 0` and the non-degenerate `d = 2`. Each
instantiation rests on a private proof that its profile satisfies the
volume-coordinate balance.

## Main results

- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.pfr_beats_cstr_at_unit_conditions`:
  at unit conditions the stirred-tank conversion `1 / 2` is strictly below the plug-flow
  conversion `1 - exp (-1)`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.pfr_ne_cstr_at_unit_conditions`:
  the two unit-condition conversions differ, via the equality-if-and-only-if case.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.pfr_eq_cstr_at_zero_rate`:
  at zero rate the two reactor-level conversions agree, via the equality-if-and-only-if
  case at `Da = 0`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.pfr_beats_cstr_at_nonunit_conditions`:
  at rate 1, feed 3, volume 2 and flow 1 (`Da = 2`) the stirred-tank conversion `2 / 3`
  is strictly below the plug-flow conversion `1 - exp (-2)`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.nonunit_outlet_value`:
  at rate 1, feed 3, volume 2 and flow 1 the plug-flow outlet is `3 * exp (-2)`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.scaled_flow_outlet_value`:
  at rate 1, feed 1, volume 1 and flow 2 the plug-flow outlet is `exp (-(1 / 2))`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.pfr_beats_cstr_at_scaled_flow`:
  at rate 1, feed 1, volume 1 and flow 2 (`Da = 1 / 2`) the stirred-tank conversion
  `(1 / 2) / (1 + 1 / 2)` is strictly below the plug-flow conversion `1 - exp (-(1 / 2))`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.damkohler_two_strict`: the
  strict Damköhler inequality at `d = 2`.
- `PhyslibExtTest.Chemistry.FirstOrderConversionComparison.damkohler_zero_equality`: the
  Damköhler equality case at `d = 0`.
-/

@[expose] public section

namespace PhyslibExtTest.Chemistry.FirstOrderConversionComparison

/-- The unit batch profile `Chemistry.Kinetics.firstOrderSol 1 1` satisfies the
volume-coordinate plug-flow balance on `Set.Icc 0 1` with `Q_f = 1` and `k = 1`. -/
private lemma unit_profile_balance : ∀ v ∈ Set.Icc (0:ℝ) 1,
    HasDerivWithinAt (Chemistry.Kinetics.firstOrderSol 1 1)
      ((1:ℝ)⁻¹ • (-1 * Chemistry.Kinetics.firstOrderSol 1 1 v)) (Set.Icc 0 1) v := by
  intro v _
  have h : HasDerivWithinAt (Chemistry.Kinetics.firstOrderSol 1 1)
      (-1 * Chemistry.Kinetics.firstOrderSol 1 1 v) (Set.Icc 0 1) v :=
    (Chemistry.Kinetics.hasDerivAt_firstOrderSol 1 1 v).hasDerivWithinAt
  simpa using h

/-- The constant unit profile satisfies the volume-coordinate plug-flow balance on
`Set.Icc 0 1` with `Q_f = 1` and `k = 0`: both sides are `0`. -/
private lemma zero_rate_profile_balance : ∀ v ∈ Set.Icc (0:ℝ) 1,
    HasDerivWithinAt (fun _ => (1:ℝ))
      ((1:ℝ)⁻¹ • (-0 * (fun _ => (1:ℝ)) v)) (Set.Icc 0 1) v := by
  intro v _
  have h : HasDerivWithinAt (fun _ => (1:ℝ)) 0 (Set.Icc (0:ℝ) 1) v :=
    (hasDerivAt_const v (1:ℝ)).hasDerivWithinAt
  simpa using h

/-- The batch profile `Chemistry.Kinetics.firstOrderSol 3 1` satisfies the
volume-coordinate plug-flow balance on `Set.Icc 0 2` with `Q_f = 1` and `k = 1`. -/
private lemma nonunit_profile_balance : ∀ v ∈ Set.Icc (0:ℝ) 2,
    HasDerivWithinAt (Chemistry.Kinetics.firstOrderSol 3 1)
      ((1:ℝ)⁻¹ • (-1 * Chemistry.Kinetics.firstOrderSol 3 1 v)) (Set.Icc 0 2) v := by
  intro v _
  have h : HasDerivWithinAt (Chemistry.Kinetics.firstOrderSol 3 1)
      (-1 * Chemistry.Kinetics.firstOrderSol 3 1 v) (Set.Icc 0 2) v :=
    (Chemistry.Kinetics.hasDerivAt_firstOrderSol 3 1 v).hasDerivWithinAt
  simpa using h

/-- The rescaled batch profile `fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)`
satisfies the volume-coordinate plug-flow balance on `Set.Icc 0 1` with `Q_f = 2` and
`k = 1`: the chain rule contributes the `(2:ℝ)⁻¹` residence-time scaling. -/
private lemma scaled_flow_profile_balance : ∀ v ∈ Set.Icc (0:ℝ) 1,
    HasDerivWithinAt (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
      ((2:ℝ)⁻¹ • (-1 * (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) v))
      (Set.Icc 0 1) v := by
  intro v _
  have hinner : HasDerivAt (fun v : ℝ => v / 2) ((1:ℝ) / 2) v :=
    (hasDerivAt_id' v).div_const 2
  have houter : HasDerivAt (Chemistry.Kinetics.firstOrderSol 1 1)
      (-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) (v / 2) :=
    Chemistry.Kinetics.hasDerivAt_firstOrderSol 1 1 (v / 2)
  have hcomp : HasDerivAt
      (Chemistry.Kinetics.firstOrderSol 1 1 ∘ (fun v : ℝ => v / 2))
      ((-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) * ((1:ℝ) / 2)) v :=
    HasDerivAt.comp (x := v) houter hinner
  have hwith : HasDerivWithinAt (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
      ((-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) * ((1:ℝ) / 2))
      (Set.Icc 0 1) v :=
    hcomp.hasDerivWithinAt
  change HasDerivWithinAt (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
    ((2:ℝ)⁻¹ • (-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))) (Set.Icc 0 1) v
  have hscale : (2:ℝ)⁻¹ • (-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
      = (-1 * Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) * ((1:ℝ) / 2) := by
    rw [smul_eq_mul]
    ring
  rw [hscale]
  exact hwith

/-- At unit rate, feed, volume and flow (`Da = 1`), the stirred-tank conversion `1 / 2`
is strictly below the plug-flow conversion `1 - exp (-1)`. -/
public theorem pfr_beats_cstr_at_unit_conditions : (1:ℝ)/2 < 1 - Real.exp (-1) := by
  obtain ⟨_, hP, hC, _, _, _, hstrict⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 1 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 1 1)
      (Chemistry.Kinetics.firstOrderSol_zero 1 1) unit_profile_balance
  have h1 : (1:ℝ) * (1/1) = 1 := by norm_num
  have hpos : (0:ℝ) < 1 * (1/1) := by norm_num
  have hlt := hstrict hpos
  rw [hC, hP, h1] at hlt
  have hhalf : (1:ℝ)/(1+1) = 1/2 := by norm_num
  rw [hhalf] at hlt
  exact hlt

/-- At unit conditions the two conversions differ, through the equality-if-and-only-if
case at the nonzero Damköhler number `Da = 1`. -/
public theorem pfr_ne_cstr_at_unit_conditions : (1:ℝ) - Real.exp (-1) ≠ 1/2 := by
  obtain ⟨_, hP, hC, _, _, hiff, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 1 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 1 1)
      (Chemistry.Kinetics.firstOrderSol_zero 1 1) unit_profile_balance
  have h1 : (1:ℝ) * (1/1) = 1 := by norm_num
  have hne : 1 - Chemistry.Kinetics.firstOrderSol 1 1 1 / 1 ≠
      1 - Engineering.Process.CSTR.steady 1 1 1 1 / 1 := by
    intro h
    have h0 := hiff.mp h
    rw [h1] at h0
    exact one_ne_zero h0
  rw [hP, hC, h1] at hne
  have hhalf : (1:ℝ)/(1+1) = 1/2 := by norm_num
  rw [hhalf] at hne
  exact hne

/-- At zero rate (`k = 0`, so `Da = 0`), the reactor-level conversions agree: the
plug-flow conversion of the constant unit profile equals the stirred-tank conversion. -/
public theorem pfr_eq_cstr_at_zero_rate :
    1 - (fun _ => (1:ℝ)) 1 / 1 = 1 - Engineering.Process.CSTR.steady 1 1 0 1 / 1 := by
  obtain ⟨_, _, _, _, _, hiff, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      0 1 1 1 le_rfl zero_lt_one zero_lt_one zero_lt_one
      (fun _ => (1:ℝ)) rfl zero_rate_profile_balance
  have h0 : (0:ℝ) * (1/1) = 0 := by norm_num
  exact hiff.mpr h0

/-- At rate 1, feed 3, volume 2 and flow 1 (`Da = 2`), the stirred-tank conversion
`2 / 3` is strictly below the plug-flow conversion `1 - exp (-2)`. -/
public theorem pfr_beats_cstr_at_nonunit_conditions : (2:ℝ)/3 < 1 - Real.exp (-2) := by
  obtain ⟨_, hP, hC, _, _, _, hstrict⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 3 2 1 zero_le_one (by norm_num) (by norm_num) zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 3 1)
      (Chemistry.Kinetics.firstOrderSol_zero 3 1) nonunit_profile_balance
  have h2 : (1:ℝ) * (2/1) = 2 := by norm_num
  have hpos : (0:ℝ) < 1 * (2/1) := by norm_num
  have hlt := hstrict hpos
  rw [hC, hP, h2] at hlt
  have h23 : (2:ℝ)/(1+2) = 2/3 := by norm_num
  rw [h23] at hlt
  exact hlt

/-- At rate 1, feed 3, volume 2 and flow 1, the plug-flow outlet of the batch profile
is `3 * exp (-2)`. -/
public theorem nonunit_outlet_value :
    Chemistry.Kinetics.firstOrderSol 3 1 2 = 3 * Real.exp (-2) := by
  obtain ⟨hsol, _, _, _, _, _, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 3 2 1 zero_le_one (by norm_num) (by norm_num) zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 3 1)
      (Chemistry.Kinetics.firstOrderSol_zero 3 1) nonunit_profile_balance
  rw [hsol]
  change (3:ℝ) * Real.exp (-1 * (2/1)) = 3 * Real.exp (-2)
  have harg : (-1:ℝ) * (2/1) = -2 := by norm_num
  rw [harg]

/-- At rate 1, feed 1, volume 1 and flow 2 (`τ = 1 / 2`, `Da = 1 / 2`), the plug-flow
outlet of the rescaled batch profile is `exp (-(1 / 2))`. -/
public theorem scaled_flow_outlet_value :
    (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) 1 = Real.exp (-(1 / 2)) := by
  obtain ⟨hsol, _, _, _, _, _, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 2 zero_le_one zero_lt_one zero_lt_one (by norm_num)
      (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
      (by simpa using Chemistry.Kinetics.firstOrderSol_zero 1 1)
      scaled_flow_profile_balance
  have hout : (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2)) 1
      = Chemistry.Kinetics.firstOrderSol 1 1 (1 / 2) := hsol
  rw [hout]
  change (1:ℝ) * Real.exp (-1 * (1 / 2)) = Real.exp (-(1 / 2))
  have harg : (-1:ℝ) * (1 / 2) = -(1 / 2) := by ring
  rw [harg, one_mul]

/-- At rate 1, feed 1, volume 1 and flow 2 (`Da = 1 / 2`), the stirred-tank conversion
`(1 / 2) / (1 + 1 / 2)` is strictly below the plug-flow conversion `1 - exp (-(1 / 2))`. -/
public theorem pfr_beats_cstr_at_scaled_flow :
    ((1 / 2):ℝ) / (1 + 1 / 2) < 1 - Real.exp (-(1 / 2)) := by
  obtain ⟨_, hP, hC, _, _, _, hstrict⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 2 zero_le_one zero_lt_one zero_lt_one (by norm_num)
      (fun v => Chemistry.Kinetics.firstOrderSol 1 1 (v / 2))
      (by simpa using Chemistry.Kinetics.firstOrderSol_zero 1 1)
      scaled_flow_profile_balance
  have hDa : (1:ℝ) * (1 / 2) = 1 / 2 := by norm_num
  have hpos : (0:ℝ) < 1 * (1 / 2) := by norm_num
  have hlt := hstrict hpos
  rw [hC, hP, hDa] at hlt
  exact hlt

/-- The strict Damköhler inequality at the non-degenerate value `d = 2`. -/
public theorem damkohler_two_strict : (2:ℝ)/(1+2) < 1 - Real.exp (-2) := by
  obtain ⟨_, _, _, hD, _, _, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 1 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 1 1)
      (Chemistry.Kinetics.firstOrderSol_zero 1 1) unit_profile_balance
  obtain ⟨hle2, heq2⟩ := hD 2 (by norm_num)
  exact lt_of_le_of_ne hle2 (fun h => (by norm_num : (2:ℝ) ≠ 0) (heq2.mp h.symm))

/-- The Damköhler equality case at `d = 0`. -/
public theorem damkohler_zero_equality : (1:ℝ) - Real.exp (-0) = 0/(1+0) := by
  obtain ⟨_, _, _, hD, _, _, _⟩ :=
    Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison
      1 1 1 1 zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (Chemistry.Kinetics.firstOrderSol 1 1)
      (Chemistry.Kinetics.firstOrderSol_zero 1 1) unit_profile_balance
  obtain ⟨_, heq0⟩ := hD 0 le_rfl
  exact heq0.mpr rfl

end PhyslibExtTest.Chemistry.FirstOrderConversionComparison
