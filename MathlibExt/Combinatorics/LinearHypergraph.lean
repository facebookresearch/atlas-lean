/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.Assembly
public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import MathlibExt.Combinatorics.LinearHypergraph.Bridges
public import MathlibExt.Combinatorics.LinearHypergraph.Counting
public import MathlibExt.Combinatorics.LinearHypergraph.DifficultEdge
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements
public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import MathlibExt.Combinatorics.LinearHypergraph.Greedy
public import MathlibExt.Combinatorics.LinearHypergraph.KahnListColoring
public import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges
public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium
public import MathlibExt.Combinatorics.LinearHypergraph.MolloyReedBridge
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
public import MathlibExt.Combinatorics.LinearHypergraph.Reduction
public import MathlibExt.Combinatorics.LinearHypergraph.Reordering
public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir
public import MathlibExt.Combinatorics.LinearHypergraph.UniformEmbedding
public import MathlibExt.Combinatorics.LinearHypergraph.VizingBridge
public import MathlibExt.Combinatorics.LinearHypergraph.WantedBridge

/-!
# Linear hypergraphs and the Erdős–Faber–Lovász theorem

This module imports the theory of finite linear hypergraphs developed for the proof of the
Erdős–Faber–Lovász theorem by D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof
of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698):
the shared vocabulary (`Basic`, `Family`, `Counting`), the statements of the paper's results
(`EFLStatements`), their proofs section by section, the bridges from results proved elsewhere in
`MathlibExt` (`Bridges`, `MolloyReedBridge`, `VizingBridge`), and the assembly of Theorem 1.1
(`Assembly`, `WantedBridge`). The theorem itself is
`MathlibExt.Combinatorics.ErdosFaberLovaszConjectureWanted.ErdosFaberLovaszConjecture.theorem_1_1`
in `MathlibExt.Combinatorics.ErdosFaberLovasz`.
-/
