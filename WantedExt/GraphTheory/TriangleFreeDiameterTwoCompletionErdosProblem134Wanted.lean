/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Completing sparse triangle-free graphs to diameter two (Erdős Problem 134)

Erdős Problem 134: let `ε, δ > 0` and `n` be large in terms of `ε` and `δ`. Can every triangle-free
graph on `n` vertices with maximum degree `< n^{1/2 - ε}` be made into a triangle-free graph of
diameter `2` by adding at most `δ n²` edges?
-/

module

public import MathlibExt.GraphTheory.TriangleFreeCompletion
