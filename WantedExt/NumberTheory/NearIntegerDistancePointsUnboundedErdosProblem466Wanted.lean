/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Points with distances far from integers, lower bound (Erdős Problem 466)

Erdős Problem 466: with `N(X, δ)` as in Problem 465, is there `δ > 0` with `N(X, δ) → ∞` as `X → ∞`?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466`, along with its other
imports `Batteries.Util.ProofWanted` and
`MathlibExt.NumberTheory.NearIntegerDistancePointsSharedDefs`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.NearIntegerDistancePointsSharedDefs
public import MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466
