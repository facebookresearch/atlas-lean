/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List chromatic number of almost all graphs (Erdős Problem 799)

Erdős Problem 799 (Erdős, Rubin and Taylor): is `χ_L(G) = o(n)` for almost all graphs on `n`
vertices?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799`, along with its other imports
`Batteries.Util.ProofWanted` and `MathlibExt.Combinatorics.SimpleGraph.ListColoring`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
public import MathlibExt.GraphTheory.RandomGraphListChromaticErdosProblem799
