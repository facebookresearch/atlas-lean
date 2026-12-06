/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.KendallTau
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat

/-! # Maximal thresholded Kendall tau colocalization statistic -/

@[expose] public noncomputable section

namespace WantedExt.Biology.MaximalThresholdedKendallTauWanted

open ProbabilityTheory
open scoped BigOperators

/-- Sample Kendall tau-a on the retained indices, including ties in the denominator. -/
def retainedTau {n : ℕ} (x : Fin n → ℝ × ℝ) (I : Finset (Fin n)) : ℝ :=
  uStatistic kendallTauKernel (fun i : Fin I.card => x (I.equivFin.symm i).val)

/-- Both coordinate thresholds are inclusive. -/
def retainedIndices {n : ℕ} (x : Fin n → ℝ × ℝ) (tX tY : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => tX ≤ (x i).1 ∧ tY ≤ (x i).2)

/-- Standardized thresholded tau, with negative infinity for at most one retained observation. -/
def thresholdScore {n : ℕ} (x : Fin n → ℝ × ℝ) (tX tY : ℝ) : WithBot ℝ :=
  let I := retainedIndices x tX tY
  let m : ℝ := I.card
  if 2 ≤ I.card then
    ↑(retainedTau x I * Real.sqrt (9 * m * (m - 1) / (2 * (2 * m + 5))))
  else ⊥

/-- One-based order statistic of a coordinate, preserving repeated observations.
The default is used only outside ranks `1, ..., n`. -/
def orderStatistic {n : ℕ} (a : Fin n → ℝ) (r : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).val.map a).sort (· ≤ ·)).getD (r - 1) 0

/-- Maximum over a finite rank grid; an empty grid has value negative infinity. -/
def rankMaximum {n : ℕ} (x : Fin n → ℝ × ℝ) (R : Finset ℕ) : WithBot ℝ :=
  (R.product R).sup (fun p => thresholdScore x
    (orderStatistic (fun i => (x i).1) p.1) (orderStatistic (fun i => (x i).2) p.2))

/-- Exact statistic on ranks `floor(n / 2), ..., n`, interpreted for `n ≥ 2`. -/
def maximalTau {n : ℕ} (x : Fin n → ℝ × ℝ) : WithBot ℝ :=
  rankMaximum x (Finset.Icc (n / 2) n)

/-- Geometric approximation grid for `n ≥ 3`, using the natural logarithm and integer floor
before restricting to the admissible one-based ranks. -/
def approximationRanks (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (n / 2) n).filter (fun r => ∃ j : ℕ, 0 < j ∧
    (r : ℤ) = ⌊(n : ℝ) - (1 + 1 / Real.log (Real.log (n : ℝ))) ^ j⌋)

/-- Approximate maximal statistic on the geometric grid; an empty grid gives negative infinity. -/
def approximateTau {n : ℕ} (x : Fin n → ℝ × ℝ) : WithBot ℝ :=
  rankMaximum x (approximationRanks n)

/-- For `n ≥ 2` finite real pairs, the retained-sample Kendall tau-a is the ordered
sum over distinct retained indices divided by `m(m-1)`. The imported sign-product kernel
assigns zero to ties in either coordinate. The standardized score uses inclusive coordinate
thresholds and negative infinity when at most one observation is retained.

The maximum over thresholds at or above the coordinate order statistics of rank
`floor(n / 2)` equals the finite rank maximum `maximalTau`: it is attained and bounds every
admissible threshold score. Order statistics sort the coordinates separately with multiplicity.
For `n ≥ 3`, `log(log n)` is positive, and `approximateTau` restricts the maximum to the grid
`approximationRanks`, with negative infinity for an empty grid.

Source: S. Wang, E. T. Arena, K. W. Eliceiri and M. Yuan, "Automated and Robust Quantification
of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/TIP.2017.2763821.
Manuscript arXiv:1710.00965v1 (2017), Sections II and III-B, equations (5)–(6),
https://doi.org/10.48550/arXiv.1710.00965. -/
public theorem_wanted maximalTau_spec (n : ℕ) (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n) :
    (∀ I : Finset (Fin n), 2 ≤ I.card →
      retainedTau x I =
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i),
          kendallTauKernel (fun a => if a = 0 then x i else x j)) /
            ((I.card : ℝ) * ((I.card : ℝ) - 1))) ∧
    IsGreatest {z : WithBot ℝ | ∃ tX tY : ℝ,
      orderStatistic (fun i => (x i).1) (n / 2) ≤ tX ∧
      orderStatistic (fun i => (x i).2) (n / 2) ≤ tY ∧
      z = thresholdScore x tX tY} (maximalTau x) ∧
    (∀ (_hn3 : 3 ≤ n),
      0 < Real.log (Real.log (n : ℝ)) ∧
      approximateTau x ≤ maximalTau x ∧
      (approximationRanks n = ∅ → approximateTau x = ⊥))

end WantedExt.Biology.MaximalThresholdedKendallTauWanted
