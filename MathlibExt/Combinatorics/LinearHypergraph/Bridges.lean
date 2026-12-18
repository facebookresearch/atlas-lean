/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Bridges.LargeEdges
public import MathlibExt.Combinatorics.LinearHypergraph.Bridges.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.Bridges.Matchings

/-!
# Statements of the Erdős–Faber–Lovász proof from proved results

This file collects the derivations of the `Prop`-valued statements of
`LinearHypergraph.EFLStatements` from results proved elsewhere in `MathlibExt` with a different
Lean phrasing, for the proof of Theorem 1.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698).
-/
