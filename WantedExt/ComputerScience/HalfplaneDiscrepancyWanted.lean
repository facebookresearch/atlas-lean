/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace MathlibExt.ComputerScience.HalfplaneDiscrepancy

open MeasureTheory

/-- The unit square `[0, 1]²`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0, 0) (1, 1)

/-- The halfplane with the given normal and offset, closed when `closed = true`.
The discrepancy family below requires a nonzero normal. -/
def halfplane (closed : Bool) (normal : ℝ × ℝ) (offset : ℝ) : Set (ℝ × ℝ) :=
  {p | if closed then normal.1 * p.1 + normal.2 * p.2 ≤ offset
    else normal.1 * p.1 + normal.2 * p.2 < offset}

/-- The area of the part of a set inside the unit square. -/
noncomputable def area (h : Set (ℝ × ℝ)) : ℝ := volume.real (h ∩ unitSquare)

/-- The proportion of the finite point set that lies in a set. -/
noncomputable def empiricalMeasure (P : Finset (ℝ × ℝ)) (h : Set (ℝ × ℝ)) : ℝ :=
  (((P : Set (ℝ × ℝ)) ∩ h).ncard : ℝ) / (P.card : ℝ)

/-- The absolute difference between area and empirical measure. -/
noncomputable def discrepancy (P : Finset (ℝ × ℝ)) (h : Set (ℝ × ℝ)) : ℝ :=
  |area h - empiricalMeasure P h|

/-- Discrepancy values over all closed or all open halfplanes of every orientation. -/
def discrepancyValues (P : Finset (ℝ × ℝ)) (closed : Bool) : Set ℝ :=
  {d | ∃ (normal : ℝ × ℝ) (offset : ℝ), normal ≠ 0 ∧
    d = discrepancy P (halfplane closed normal offset)}

/-- The supremum of discrepancy over all closed halfplanes. -/
noncomputable def halfplaneDiscrepancy (P : Finset (ℝ × ℝ)) : ℝ :=
  sSup (discrepancyValues P true)

/-- For a finite nonempty point set in the unit square, halfplane discrepancy is
the least upper bound of the closed-halfplane discrepancies and also the supremum
over open and closed halfplanes together. Closed halfplanes count boundary points;
open halfplanes exclude them. Complementary open and closed halfplanes have
complementary area and empirical measures, so either boundary convention is allowed
when taking the supremum.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 15, "Halfplane Discrepancy",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted halfplaneDiscrepancy_spec (P : Finset (ℝ × ℝ))
    (hP : P.Nonempty) (hU : (P : Set (ℝ × ℝ)) ⊆ unitSquare) :
    IsLUB (discrepancyValues P true) (halfplaneDiscrepancy P) ∧
      halfplaneDiscrepancy P = sSup (discrepancyValues P true ∪ discrepancyValues P false)

end MathlibExt.ComputerScience.HalfplaneDiscrepancy
