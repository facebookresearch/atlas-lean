/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Turán's power sum problem (Erdős Problem 519)

Erdős Problem 519 (Turán): for `z₁, …, zₙ ∈ ℂ` with `z₁ = 1`, is there an absolute `c > 0` with
`max_{1 ≤ k ≤ n} |∑ᵢ zᵢ ^ k| > c`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Norm
public import MathlibExt.Analysis.TuranPowerSumLowerBound
