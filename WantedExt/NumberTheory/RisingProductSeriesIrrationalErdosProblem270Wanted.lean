/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Irrationality of rising-product series (Erdős Problem 270)

Erdős Problem 270: let `f(n) → ∞`. Is `∑_{n ≥ 1} 1/((n + 1) ⋯ (n + f(n)))` irrational?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.NumberTheory.RisingProductSeries

/-!
The original declarations for Erdős Problem 270 are re-exported from
`MathlibExt.NumberTheory.RisingProductSeries`.
-/
