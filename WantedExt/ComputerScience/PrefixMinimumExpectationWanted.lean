/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.List.Nodup

@[expose] public section

open scoped BigOperators ENNReal
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)

namespace Cslib.Algorithms.Lean.Geometry.PrefixMinima

/-- The entry at zero-based index `i` is strictly smaller than every earlier entry.
The first entry qualifies; an out-of-range index does not. -/
def IsPrefixMinimum (xs : List ℝ) (i : ℕ) : Prop :=
  ∃ hi : i < xs.length,
    ∀ j : Fin xs.length, j.val < i → xs.get ⟨i, hi⟩ < xs.get j

/-- Number of strict prefix minima, including the first entry of a nonempty list. -/
noncomputable def prefixMinimumCount (xs : List ℝ) : ℕ := by
  classical
  exact ∑ i : Fin xs.length, if IsPrefixMinimum xs i.val then 1 else 0

/-- **Expected number of prefix minima of a random permutation.** For distinct real values
in uniformly random order, the entry at zero-based index `i` is a strict prefix minimum
with probability `1 / (i + 1)`. The expected count, including the first entry, is
`H_n = ∑_{i=1}^n 1/i`. For `n > 0`, its difference from `log n` lies in `[0, 1]`,
giving `H_n = log n + O(1)`. The empty list has expected count zero.

Probability uses the PMF's outer measure on events; the extended expectation equals a
finite real harmonic number, so conversion to a real loses no information.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 7, "Computing the Minimum," pp. 50–51,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem_wanted expected_prefixMinimumCount_uniformPermutation
    (xs : List ℝ) (hx : xs.Nodup) :
    let μ := uniformPermutation xs
    let E := μ.expectENN (fun ys => (prefixMinimumCount ys : ℝ≥0∞))
    (∀ i : Fin xs.length,
      μ.toOuterMeasure {ys | IsPrefixMinimum ys i.val} =
        ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹) ∧
    E = ENNReal.ofReal (harmonic xs.length : ℝ) ∧
    (harmonic xs.length : ℝ) = ∑ i ∈ Finset.Icc 1 xs.length, (i : ℝ)⁻¹ ∧
    (0 < xs.length →
      0 ≤ E.toReal - Real.log xs.length ∧
      E.toReal - Real.log xs.length ≤ 1)

end Cslib.Algorithms.Lean.Geometry.PrefixMinima

end
