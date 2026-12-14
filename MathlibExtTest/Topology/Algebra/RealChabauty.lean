/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.RealChabauty.Loci
import Mathlib.Tactic

open Filter hiding join
open Set Topology Topology.RealChabauty
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace RealChabautyTest

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

example : T2Space C := hausdorff

example : Function.Bijective grid := spacing_marks.1

example : chart 0 = line := at_zero

example : chart ∞ = origin := at_infty

example : chart (ENNReal.ofReal 3) = lattice 3 := at_spacing (by norm_num)

example : chart.symm origin = ∞ := by rw [← at_infty, ← chart_read, chart.symm_apply_apply]

example : chart.symm line = 0 := by rw [← at_zero, ← chart_read, chart.symm_apply_apply]

example (s : ℝ≥0∞) : 0 ∈ carrier (grid s) := (carrier _).zero_mem

example {H : C} (h : H ≠ line) (k : H ≠ origin) :
    ∃! a : ℝ, 0 < a ∧ H = lattice a := positive_spacing H h k

example : (6 : ℝ) ∈ carrier (lattice 3) := (mem_lattice ..).mpr ⟨2, by norm_num⟩

example : (1 : ℝ) ∉ carrier (lattice 3) := by
  intro h; have := gap (by norm_num : 0 < (3 : ℝ)) h (by norm_num); norm_num at this

example : IsClosed {p : C × ℝ | p.2 ∈ carrier p.1} := incident_closed

example : IsClosed {p : ℝ≥0∞ × ℝ | p.2 ∈ carrier (grid p.1)} := spacing_incident

example (K : Set ℝ) (hk : IsCompact K) : IsOpen (meet ⁻¹' misses K) := meet_miss K hk

example (U : Set ℝ) (hu : IsOpen U) : IsOpen (join ⁻¹' hits U) := join_hit U hu

example (p : C × C) : ContinuousAt meet p ↔ meet p = origin := meet_locus p

example (p : C × C) : ContinuousAt join p ↔ join p = line := join_locus p

example : ContinuousAt meet (lattice (Real.sqrt 2), lattice 1) := by
  apply ((simultaneous (a := Real.sqrt 2) (b := 1) (by positivity) zero_lt_one).1).mpr
  simpa using irrational_sqrt_two

example : ¬ ContinuousAt join (lattice 1, lattice 1) := by
  rw [(simultaneous (a := 1) (b := 1) zero_lt_one zero_lt_one).2]; simp

example {a b : ℝ} (h : 0 < a) (k : 0 < b) :
    ContinuousAt meet (lattice a, lattice b) ↔ ContinuousAt join (lattice a, lattice b) := by
  rw [(simultaneous h k).1, (simultaneous h k).2]

end RealChabautyTest
