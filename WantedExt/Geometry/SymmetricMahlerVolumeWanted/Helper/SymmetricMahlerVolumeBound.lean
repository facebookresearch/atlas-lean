/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace OpenProblem30000631

/-- The coordinate model of `ℝⁿ`. -/
abbrev Ambient (n : ℕ) := Fin n → ℝ

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Ambient n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Central symmetry with the symmetry center fixed at the origin. -/
def IsOriginSymmetric {n : ℕ} (K : Set (Ambient n)) : Prop :=
  ∀ x, x ∈ K ↔ -x ∈ K

/-- The polar body with respect to the standard coordinate pairing. -/
def polarBody {n : ℕ} (K : Set (Ambient n)) : Set (Ambient n) :=
  {y | ∀ x ∈ K, (∑ i : Fin n, x i * y i) ≤ 1}

/-- The closed unit ball of the `ℓ¹` norm on `ℝⁿ`. -/
def l1Ball (n : ℕ) : Set (Ambient n) :=
  {x | (∑ i : Fin n, |x i|) ≤ 1}

/-- The closed unit ball of the `ℓ∞` norm on `ℝⁿ`. -/
def linftyBall (n : ℕ) : Set (Ambient n) :=
  {x | ∀ i : Fin n, |x i| ≤ 1}

/-- Lebesgue volume in the standard coordinates on `ℝⁿ`. -/
noncomputable def euclideanVolume {n : ℕ} (K : Set (Ambient n)) : ℝ≥0∞ :=
  volume K

/-- Symmetric Mahler conjecture: every origin-symmetric convex body `K` in `ℝⁿ` has
    `vol K * vol (polarBody K) ≥ vol (l1Ball n) * vol (linftyBall n)`, and the latter product equals
    `4 ^ n / n!`. -/
def statement : Prop :=
  ∀ (n : ℕ) (K : Set (Ambient n)),
      IsConvexBody K →
      IsOriginSymmetric K →
      euclideanVolume K * euclideanVolume (polarBody K) ≥
          euclideanVolume (l1Ball n) * euclideanVolume (linftyBall n) ∧
        euclideanVolume (l1Ball n) * euclideanVolume (linftyBall n) =
          (4 : ℝ≥0∞) ^ n / (Nat.factorial n : ℝ≥0∞)

end OpenProblem30000631
