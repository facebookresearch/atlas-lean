/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A finite unit-distance obstruction to four colors

There is a finite graph with a unit-distance embedding into the Euclidean plane that admits no
proper vertex coloring with four colors. De Grey (2018) proved this; it shows that the chromatic
number of the plane is at least five.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

@[expose] public section

namespace MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFiveWanted

/-!
Source: Aubrey D. N. J. de Grey, *The chromatic number of the plane is at least 5*,
*Geombinatorics* 28 (2018), no. 1, 18–31,
https://geombinatorics.uccs.edu/archive/index.php/home/issue/view/109; author's corrected
manuscript arXiv:1804.02385v2, https://arxiv.org/abs/1804.02385v2.

The graph is finite (on `Fin n`), which makes the existence claim stronger. Its unit-distance
embedding is Mathlib's `SimpleGraph.UnitDistEmbedding`: an injective placement of the vertices
in the Euclidean plane in which every edge joins points at distance one, with no condition on
non-edges. Nonemptiness needs no separate hypothesis since the empty graph is 4-colorable.
-/

def finiteUnitDistanceObstructionNotFourColorable : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n))
    (_ : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))), ¬ G.Colorable 4

/--
There is a finite graph `N` with a unit-distance embedding into the Euclidean plane (an injective
placement of its vertices in which every edge joins points at distance one) that admits no proper
vertex coloring with four colors.
De Grey (2018) proved this; it shows that the chromatic number of the plane is at least five.

Source: Aubrey D. N. J. de Grey, *The chromatic number of the plane is at least 5*,
*Geombinatorics* 28 (2018), no. 1, 18–31,
https://geombinatorics.uccs.edu/archive/index.php/home/issue/view/109; author's corrected
manuscript arXiv:1804.02385v2, https://arxiv.org/abs/1804.02385v2.
-/
public theorem_wanted finiteUnitDistanceObstructionNotFourColorable_holds :
    finiteUnitDistanceObstructionNotFourColorable

end MathlibExt.Geometry.ChromaticNumberPlaneAtLeastFiveWanted
