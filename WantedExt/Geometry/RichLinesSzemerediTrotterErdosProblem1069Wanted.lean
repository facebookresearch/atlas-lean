/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bounding `k`-rich lines (Erdős Problem 1069)

Erdős Problem 1069 (Erdős, Croft and Purdy): given any `n` points in `ℝ²`, the number of lines
containing at least `k` of the points is, provided `k ≤ n^{1/2}`, `≪ n² / k³`.

This module re-exports the proved statement, and the definitions that moved with it, from
`MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069
