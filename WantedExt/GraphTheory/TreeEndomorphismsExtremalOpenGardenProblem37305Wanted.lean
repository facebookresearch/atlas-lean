/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Trees with the fewest and the most endomorphisms (Open Problem Garden 37305)

Open Problem Garden, Extremal problem on the number of tree endomorphism (Zhicong Lin): an
endomorphism of a graph is a map of its vertex set that preserves edges. Among all trees on `n`
vertices, the star `S_n` has the most endomorphisms and the path `P_n` the fewest.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Star
public import MathlibExt.Combinatorics.SimpleGraph.TreeEndomorphismsExtremal

@[expose] public section

namespace MathlibExt.GraphTheory.TreeEndomorphismsExtremalOpenGardenProblem37305Wanted

/-!
Source: Open Problem Garden, Extremal problem on the number of tree endomorphism (node 37305;
Zhicong Lin),
http://www.openproblemgarden.org/op/extremal_problem_on_the_number_of_tree_endomorphism.
UnsolvedMath record UM-00003283 (`OPG-37305`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Trees on `n` vertices are taken on the vertex set `Fin n` (every tree is isomorphic to one there and
the number of endomorphisms is an isomorphism invariant), with `n ≥ 1` written `n + 1` (there is no
tree on `0` vertices). An endomorphism is a graph homomorphism `T →g T`; the path is
`SimpleGraph.pathGraph` and the star is `SimpleGraph.starGraph` centred at `0`.
-/

end MathlibExt.GraphTheory.TreeEndomorphismsExtremalOpenGardenProblem37305Wanted
