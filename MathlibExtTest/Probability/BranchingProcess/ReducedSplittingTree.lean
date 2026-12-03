/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.SplittingClocks
public import MathlibExt.Probability.BranchingProcess.SplittingScale
public import MathlibExt.Probability.BranchingProcess.StoppedNodeDepths

@[expose] public section

open MathlibExt.Probability.ReducedSplitting MeasureTheory Set Real

namespace MathlibExtTest.Probability.ReducedSplitting

-- Plane order is neither chronological sorting nor reversal. An extinct sibling is pruned.
example : graft 3 (some [2]) (graft 1 none (some [1])) = some [2, 3, 1] := rfl

-- The whole atom at T belongs to the retained prefix, but an atom immediately above T stops.
example : (Measure.infinitePi (fun _ : ℕ => Measure.dirac (2 : ℝ))).real
    (stoppedCylinder 2 0 (fun _ => univ)) = 0 := by
  rw [tipCount_mass]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]

example : (Measure.infinitePi (fun _ : ℕ => Measure.dirac (3 : ℝ))).real
    (stoppedCylinder 2 0 (fun _ => univ)) = 1 := by
  rw [tipCount_mass]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]

-- A positive-mass three-tip stratum: fixes both the shift in the exponent and the tail factor.
example : (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure 1)).real
    (stoppedCylinder 1 2 (fun _ => univ)) = exp (-1) * (1 - exp (-1)) ^ 2 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) (by norm_num)
  rw [tipCount_mass, ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq
    (by norm_num : (0 : ℝ) < 1)]
  norm_num

-- First and second retained positions are distinguished; later observations do not matter.
private def sampleDepths : ℕ → ℝ
  | 0 => 2
  | 1 => 1
  | _ => 4

example : sampleDepths ∈ stoppedCylinder 2 2 (fun i => if i = 0 then {2} else {1}) := by
  intro i hi
  have hi' : i < 3 := Finset.mem_range.mp hi
  interval_cases i <;> norm_num [sampleDepths]

example : sampleDepths ∉ stoppedCylinder 2 2 (fun i => if i = 0 then {1} else {2}) := by
  intro h
  have h0 := h 0 (by decide)
  norm_num [sampleDepths] at h0

-- Joint density versus count-conditioned density: q = 1/4, a = 3/4, f(1) = 1/2.
example : planeLikelihood (1/4) (fun z => z / 2) (fun _ : Fin 1 => 1) = 1/8 := by
  norm_num [planeLikelihood, Fin.prod_univ_one]

example : planeLikelihood (1/4) (fun z => z / 2) (fun _ : Fin 1 => 1) /
    ((1/4) * (3/4)^1) = 2/3 := by
  rw [planeLikelihood_div_tipCount (3/4) (by norm_num : (1/4 : ℝ) ≠ 0)]
  norm_num [Fin.prod_univ_one]

-- Root at time zero, births at times 1 and 2; the second is on the mother's branch.
-- At sufficient fuel these depths distinguish the mother's side from the daughter's side
-- and distinguish depths from the birth times themselves.
private def fixture (p : ℕ × Bool) : ℝ := if p.2 then 10 else if p.1 ≤ 1 then 1 else 10

example : explore (fun _ => 1) (fun _ _ => 0) 4 fixture 3 0 0 0 = some [2, 3] := by
  norm_num [explore, fixture, clock_zero, clock_one, clock_one_miss, graft]

-- At fuel one the first birth uses the final unit of fuel: neither child is resolved.
-- Counting either unexplored child as a surviving tip would manufacture a depth of 3.
example : explore (fun _ => 1) (fun _ _ => 0) 4 fixture 1 0 0 0 = none := by
  norm_num [explore, fixture, clock_zero, clock_one, clock_one_miss, graft]

-- The same ordered depths persist at every fuel of at least three, hence in the actual tree.
example : reducedTree (fun _ => 1) (fun _ _ => 0) 4 fixture = some [2, 3] := by
  apply reducedTree_eq 3
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm]
  norm_num [explore, fixture, clock_zero, clock_one, clock_one_miss, graft]

-- Only a branch born at zero has positive mortality in this fixture. Its left continuation
-- dies between the first and second births; resetting its age at the first birth is wrong.
example : explore (fun _ => 1) (fun v age => if age = v then 1 else 0) 4
    (fun p => if p = (1, true) then 1/2 else fixture p) 3 0 0 0 = some [] := by
  norm_num [explore, fixture, clock_zero, clock_one, clock_one_miss, graft]

-- Both extinction and single-tip survival really occur in the observation API.
example : explore (fun _ => 0) (fun _ _ => 1) 3 (fun _ => 1) 1 0 0 0 = none := by
  norm_num [explore, clock_zero, clock_one]

example : reducedTree (fun _ => 0) (fun _ _ => 0) 3 (fun _ => 1) = some [] :=
  reducedTree_zero_rates _ _ (by norm_num) (by norm_num)

-- This is the survival event of the actual clock-built tree, not a CPP stratum.
example : clockLaw.real {u | reducedTree (fun _ => 0) (fun _ _ => 1) 1 u ≠ none} =
    exp (-1) ∧ 0 < clockLaw.real {u | reducedTree (fun _ => 0) (fun _ _ => 1) 1 u ≠ none} := by
  rw [survival_zero_birth_unit_death zero_lt_one]
  exact ⟨rfl, exp_pos _⟩

-- Nonstationary mortality: with μ(v,x) = v + x, b = 1 and v = 3, the cumulative hazard
-- is the integral of 2u - 1, namely 6, and the instantaneous hazard is 5.
example : deathKernel (fun v x => v + x) 1 3 = 5 * exp (-6) := by
  have hf : (fun u : ℝ => u + (u - 1)) = fun u => 2 * u - 1 := by funext u; ring
  rw [deathKernel, hf, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

-- Critical, subcritical, and zero-birth boundaries of the *integral-defined* scale.
example : ageIndependentScale (fun _ => 2) (fun _ => 2) 5 3 = 7 := by
  norm_num [ageIndependentScale_const, homogeneousScale_critical]

example : homogeneousScale 1 2 1 = 2 - exp (-1) := by
  rw [homogeneousScale_of_ne (by norm_num)]
  ring_nf

example (d t : ℝ) : homogeneousScale 0 d t = 1 := by simp [homogeneousScale]

/-- The unrestricted cylinder for three tips excludes a two-tip tree, independent of depths. -/
theorem two_tips_not_three : (some [1] : DepthTree) ∉ treeRectangle 2 (fun _ => univ) := by
  rw [mem_treeRectangle_univ]
  simp

end MathlibExtTest.Probability.ReducedSplitting
