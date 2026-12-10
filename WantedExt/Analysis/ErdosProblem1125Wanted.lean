/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1125

A function `f : ℝ → ℝ` with `2 f(x) ≤ f(x + h) + f(x + 2h)` for all `x` and all `h > 0` is monotone
(Laczkovich).

This module re-exports the statement and its proof from `MathlibExt.Analysis.ErdosProblem1125`,
along with its other import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ErdosProblem1125
