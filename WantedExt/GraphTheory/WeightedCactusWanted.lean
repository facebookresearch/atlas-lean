/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.WeightedCactus
public import Mathlib.Basic.Real.Basic

/-!
# Weighted cactus multigraphs
-/

@[expose] public section

namespace WeightedCactus

/-- **The λ-weighting of a cactus.** For a connected multigraph in which every edge lies on
at most one cycle (cycles have length at least two, including parallel-edge two-cycles),
and a real parameter `λ > 0`, construct edge weights assigning `λ` to every tree edge and
`λ / 2` to every cycle edge. Tree edges lie on no such cycle; cycle edges lie on one.

Source: Efim A. Dinits, Alexander V. Karzanov, Michael V. Lomonosov,
"On the Structure of a System of Minimum Edge Cuts of a Graph",
*Studies in Discrete Optimization* (1976). -/
def_wanted lambda_weighting {V E : Type*} (H : Graph V E) (_hH : IsCactus H)
    (lam : ℝ) (_hlam : 0 < lam) :
    {w : H.edgeSet → ℝ //
      (∀ e : H.edgeSet, IsTreeEdge H e.val → w e = lam) ∧
      (∀ e : H.edgeSet, IsCycleEdge H e.val → w e = lam / 2)}

end WeightedCactus
