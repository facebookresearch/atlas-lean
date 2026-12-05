/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set

namespace OpenProblem32

/-- A set in Euclidean `n`-space is Kakeya when it contains a closed unit line
segment parallel to every direction. -/
def IsKakeya (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
    ∃ x : EuclideanSpace ℝ (Fin n), segment ℝ x (x + v) ⊆ K

/-- Every Kakeya set in Euclidean `n`-space has Hausdorff dimension `n`. -/
def statement : Prop :=
  ∀ n : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsKakeya n K → dimH K = (n : ENNReal)

end OpenProblem32
