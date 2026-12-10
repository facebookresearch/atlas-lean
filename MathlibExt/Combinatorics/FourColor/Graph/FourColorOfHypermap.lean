/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Assembly
public import MathlibExt.Combinatorics.FourColor.Graph.Kuratowski

/-!
# The four color theorem for graphs from the hypermap version

The four color theorem for planar bridgeless hypermaps implies the four color theorem for finite
simple graphs without `K₅` and `K₃,₃` minors: a minimal counterexample is 3-connected
(`colorable_of_not_isVertexConnected_three`), a 3-connected graph without such minors has a
planar rotation system (`exists_planar_rotationSystem`), and a coloring of the faces of the dual
hypermap colors its vertices (`RotationSystem.colorable_of_planar`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Four color theorem from the hypermap version.** If every planar bridgeless hypermap is
four-colorable, then every simple graph $G$ on a finite vertex set without $K_5$ and $K_{3,3}$
minors, given with boundary lengths $\ell$ such that $u$ and $v$ are adjacent if and only if
$u \ne v$ and $\ell(u, v) > 0$, has a proper vertex coloring with four colors. -/
theorem fourColorTheorem_of_hypermap
    (h : ∀ M : Hypermap, M.Planar → M.Bridgeless → M.FourColorable)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (planar : IsPlanar G)
    (_boundaryLength : V → V → ℕ)
    (_adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ 0 < _boundaryLength u v) :
    G.Colorable 4 :=
  colorable_of_isPlanar_of_rotationSystem h
    (fun V _ _ G _ hG hp => exists_planar_rotationSystem V G hG hp) G planar

end MetaMathlibExt.FourColor
