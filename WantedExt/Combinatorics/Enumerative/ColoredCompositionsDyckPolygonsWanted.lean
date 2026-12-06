/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionPartialBell
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionsDyckPolygons
public import MathlibExt.Combinatorics.Enumerative.ColoredDyckPathPartialBell
public import MathlibExt.Combinatorics.Enumerative.ColoredPolygonDissectionComposition
public import MathlibExt.Combinatorics.Enumerative.ColoredPolygonDissectionPartialBell
public import MathlibExt.Combinatorics.Enumerative.PartialBellPolynomial
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionDyckPathCount

/-!
# Colored compositions, Dyck paths, and polygon partitions

Statements from Gil, Hoover, and Shearer, *Bijections Between Colored
Compositions, Dyck Paths, and Polygon Partitions*, Journal of Integer Sequences
27 (2024), Article 24.5.2. A coloring sequence is `γ : ℕ → ℕ`; only the values
`γ j` with `j ≥ 1` enter (`γ 0` is unused).

* `coloredCompositionCount γ n k` (`c_{n,k}(γ)`): compositions of `n` with `k`
  parts, part `j` taking `γ j` colors.
* `coloredDyckPathCount γ n k` (`d_{n,k}(γ)`): Dyck paths (Mathlib's `DyckWord`)
  of semilength `n` with `k` peaks, the primitive block `U D^j` formed by a peak
  and its maximal descent taking `γ j` colors.
* `coloredPolygonDissectionCount γ n k` (`p_{n,k}(γ)`): partitions of a rooted
  convex `(n+2)`-gon by `k - 1` noncrossing diagonals into `k` polygons, each
  `(j+2)`-gon taking `γ j` colors. The vertices are `0, …, n+1` in cyclic order
  and the root (base) side is `(0, n+1)`.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
