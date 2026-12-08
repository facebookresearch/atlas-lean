/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Strongly regular graphs with `λ = 1` and rank `3` (Kourovka Notebook Problem 10.28)

Kourovka Notebook, Archive of Solved Problems, Problem 10.28 (A. A. Makhnëv): is it true that finite
strongly regular graphs with `λ = 1` have rank `3`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import MathlibExt.Combinatorics.SimpleGraph.StronglyRegularLambdaOneRankThree

@[expose] public section

namespace MathlibExt.GraphTheory.StronglyRegularLambdaOneRankThreeKourovka10Problem28Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.28 (A. A.
Makhnëv). UnsolvedMath record UM-00700643 (`KOU-10.28`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Strongly regular is Mathlib's `SimpleGraph.IsSRGWith n k 1 μ` on a finite vertex type. Rank `3`
means that the automorphism group is transitive on vertices, on ordered pairs of adjacent vertices
and on ordered pairs of distinct non-adjacent vertices. With this reading the degenerate graphs that
`IsSRGWith` admits with `λ = 1` (complete graphs, empty graphs, disjoint unions of triangles) have
rank `3`, so they are not counterexamples.
-/



end MathlibExt.GraphTheory.StronglyRegularLambdaOneRankThreeKourovka10Problem28Wanted
