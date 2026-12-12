/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Euclidean signed-prefix and Steinitz constants -/

@[expose] public section

open scoped BigOperators ENNReal

namespace MathlibExt.Geometry.EuclideanPrefixBounds

/-- A radius `r` bounds signed prefixes in dimension `d` at length `m` if every sequence
of `m` vectors in the closed Euclidean unit ball admits one choice of signs, in the
original order, such that every prefix has norm at most `r`. A Boolean sign gives
`+1` for `true` and `-1` for `false`. The empty prefix has norm zero.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), 301–316, §1, condition (ss), p. 302,
https://doi.org/10.1002/rsa.20373. -/
def IsSignedPrefixBound (d m : ℕ) (r : ℝ≥0∞) : Prop :=
  ∀ x : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖x i‖ ≤ 1) →
    ∃ sign : Fin m → Bool, ∀ k : ℕ, k ≤ m →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
        (if sign i then (1 : ℝ) else -1) • x i‖ₑ ≤ r

/-- A radius `r` bounds rearranged prefixes in dimension `d` at length `m` if every
zero-sum sequence of `m` vectors in the closed Euclidean unit ball admits a permutation
such that every prefix has norm at most `r`. The vectors are not signed. The empty prefix
has norm zero.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §1, condition (st), p. 302. -/
def IsSteinitzPrefixBound (d m : ℕ) (r : ℝ≥0∞) : Prop :=
  ∀ x : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, ‖x i‖ ≤ 1) → (∑ i, x i) = 0 →
    ∃ π : Equiv.Perm (Fin m), ∀ k : ℕ, k ≤ m →
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), x (π i)‖ₑ ≤ r

/-- The fixed-length Euclidean signed-series constant is the infimum of the nonnegative
radii bounding all length-`m` sequences of unit-ball vectors by signed prefixes.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §1, condition (ss), p. 302. -/
noncomputable def signedSeriesConstantAtLength (d m : ℕ) : ℝ≥0∞ :=
  sInf {r | IsSignedPrefixBound d m r}

/-- The fixed-length Euclidean Steinitz constant is the infimum of the nonnegative
radii bounding rearranged prefixes for every zero-sum length-`m` sequence in the unit ball.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §1, condition (st), p. 302. -/
noncomputable def steinitzConstantAtLength (d m : ℕ) : ℝ≥0∞ :=
  sInf {r | IsSteinitzPrefixBound d m r}

/-- The Euclidean signed-series constant is the supremum of the fixed-length signed-series
constants over all positive lengths. Using extended nonnegative reals allows an unbounded
supremum without a totalization to zero.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §1, p. 302. -/
noncomputable def signedSeriesConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ m : ℕ, signedSeriesConstantAtLength d (m + 1)

/-- The Euclidean Steinitz constant is the supremum of the fixed-length Steinitz constants
for zero-sum rearrangements over all positive lengths, in the extended nonnegative reals.

Source: W. Banaszczyk, *On series of signed vectors and their rearrangements*,
Random Structures & Algorithms 40(3) (2012), §1, p. 302. -/
noncomputable def steinitzConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ m : ℕ, steinitzConstantAtLength d (m + 1)

end MathlibExt.Geometry.EuclideanPrefixBounds
