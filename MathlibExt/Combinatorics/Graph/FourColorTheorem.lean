/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ForbiddenMinors
public import MathlibExt.Combinatorics.FourColor.Graph.FourColorOfHypermap
public import MathlibExt.Combinatorics.FourColor.FourColorHypermap

/-!
# The four color theorem

The four color theorem for finite simple graphs without `K₅` and `K₃,₃` minors, combining the
graph-to-hypermap reduction (`FourColor.fourColorTheorem_of_hypermap`) with the four color theorem
for planar bridgeless hypermaps (`FourColor.Hypermap.four_color_hypermap`).
-/

namespace MetaMathlibExt

@[expose] public section

-- `[Fintype V]` is kept verbatim from the wanted statement, although `Finite V` would suffice.
set_option linter.unusedFintypeInType false in
/-- **Four color theorem.** Let $G$ be a simple graph on a finite vertex set $V$ that has neither
$K_5$ nor $K_{3,3}$ as a minor, and let $\ell$ assign a natural number $\ell(u, v)$ to every
ordered pair of vertices $u, v$ such that $u$ and $v$ are adjacent in $G$ if and only if
$u \ne v$ and $\ell(u, v) > 0$. Then $G$ has a proper vertex coloring with four colors.

Here the vertices stand for the regions of a map and $\ell(u, v)$ for the length of their common
boundary, so regions that meet only at a corner are not adjacent. Without the minor condition the
conclusion fails: $K_5$ needs five colors.

Source: https://en.wikipedia.org/wiki/Four_color_theorem (statement four-color-s1). -/
theorem fourColorTheorem {V : Type} [Fintype V] (G : SimpleGraph V)
    (planar : IsPlanar G)
    (boundaryLength : V → V → ℕ)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ 0 < boundaryLength u v) :
    G.Colorable 4 :=
  FourColor.fourColorTheorem_of_hypermap
    FourColor.Hypermap.four_color_hypermap G planar boundaryLength adj

end

end MetaMathlibExt
