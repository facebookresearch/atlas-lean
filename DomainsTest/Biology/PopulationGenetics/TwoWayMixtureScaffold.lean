/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoWayMixtureScaffold
import DomainsTest.Biology.PopulationGenetics.TreeFStatistics

/-! # Examples for the two-way scaffold fitting equations -/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.FStatistics
  MathlibExt.Biology.PopulationGenetics.TreeFStatistics
  MathlibExt.Biology.PopulationGenetics.TwoWayMixtureScaffold

-- The split points are at -2 and 6 on a path from -5 to 10. At mixing fraction 1/3
-- the three rows have different slopes in the split coordinates. These values may also be
-- computed directly from the path distances (3,11), (4,4), and (12,4), respectively.
example : let q := fitCoefficients 3 (1 / 3) 2 3 1
    ScaffoldSite.left.row 5 7 q = 68 / 9 ∧
    (ScaffoldSite.middle 2).row 5 7 q = 29 / 9 ∧
    ScaffoldSite.right.row 5 7 q = 53 / 9 := by
  norm_num [fitCoefficients, ScaffoldSite.row]

-- At an endpoint mixture, moving the unused parental split cannot change any row.
example (L a a' b D : ℝ) : fitCoefficients L 0 a b D = fitCoefficients L 0 a' b D := by
  simp [fitCoefficients]

-- Even infinitely many copies of the same middle reference give no fourth constraint.
example : ¬Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((ScaffoldSite.left.row 0 0 q, ScaffoldSite.right.row 0 0 q),
      fun _ : ℕ => (ScaffoldSite.middle 2).row 0 0 q)) := by
  rw [scaffoldRows_injective_iff (fun _ : ℕ => 2)]
  simp

-- A minimal informative panel: both ends plus two different intermediate coordinates.
example : Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((ScaffoldSite.left.row 0 0 q, ScaffoldSite.right.row 0 0 q),
      fun i : Bool => (ScaffoldSite.middle (if i then 2 else 1)).row 0 0 q)) := by
  apply (scaffoldRows_injective_iff (fun i : Bool => if i then 2 else 1)).2
  exact ⟨false, true, by norm_num⟩

-- With one middle reference at coordinate one, even strictly interior physical fits can collide.
-- Both edge lengths are four and the connecting segment has length two.
example : let p : ℝ × ℝ × ℝ × ℝ := (1 / 2, 1, 1, 1)
    let q : ℝ × ℝ × ℝ × ℝ := (3 / 4, 1 / 3, 3, 1)
    let obs := scaffoldObservations 2 (fun _ : Unit => 1)
    p ∈ admissibleFits 4 4 ∧ q ∈ admissibleFits 4 4 ∧ p ≠ q ∧
      obs p = ((1, 1), fun _ => 2) ∧ obs q = ((1, 1), fun _ => 2) := by
  norm_num [admissibleFits, scaffoldObservations, fitCoefficients, ScaffoldSite.row,
    Set.mem_Icc, Set.mem_Ioo]

-- With the reference and both split points at the root, only the three private edges remain.
-- This checks the statistic itself on the existing finite probability-space witness.
open MathlibExtTest.Biology.PopulationGenetics.TreeFStatistics in
example : f2 μ4 Ma.freq 3 0 = 3 / 128 := by
  have hm := f2_eq_scaffoldRow Ma (fun _ : Unit => 0) () () () () () (Mx := 3)
    (x := 0) (y := 1) (z := 2) (α := 1 / 2) (u := 0) (v := 0) (L := 0)
    (a := 0) (b := 0) (h := 0) (.middle 0) (by decide) (by decide) (by decide) Ma_weight
    (fun _ e => by fin_cases e <;> simp [Ma]) (fun _ e _ => by fin_cases e <;> simp [Ma])
    (by simp) (by simp) (by norm_num) (by rintro _ ⟨⟩; simp)
    (by intro i j k l; simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [ScaffoldSite.foot]) (by simp [ScaffoldSite.foot])
  exact hm.2.trans (by norm_num [Ma, T, ScaffoldSite.row, fitCoefficients, mixedDrift])
