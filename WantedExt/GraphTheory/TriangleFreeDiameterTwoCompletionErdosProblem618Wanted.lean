/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Completing sparse triangle-free graphs to diameter two (Erdős Problem 618)

Erdős Problem 618 (Erdős, Gyárfás and Ruszinkó): for a triangle-free graph `G` let `h₂(G)` be the
smallest number of edges that need to be added to `G` so that it has diameter `2` and is still
triangle-free. Is it true that if `G` has maximum degree `o(n^{1/2})` then `h₂(G) = o(n²)`?
-/

module

public import MathlibExt.GraphTheory.TriangleFreeCompletion
