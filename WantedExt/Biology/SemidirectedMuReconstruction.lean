/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SemidirectedMuDistance

/-! # Reconstruction of a strongly tree-child semidirected network -/

@[expose] public section

namespace Phylogenetics.EdgeMu.Diagram

/-- If two finite strongly tree-child networks on the same ordered leaf labels have the same
 edge-based μ-representation, there is a label-preserving isomorphism of their completions.
 Neither input is required to be complete, connected, binary, or singly rooted. Strong
 tree-childness means every internal vertex in every rooted partner has a tree child.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, Theorem 1
 (arXiv:2405.16035v2, reconstruction by Algorithms 2 and 3). -/
public theorem_wanted phyloIso_of_edgeRepresentation_eq {l : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (N : Diagram l V) (M : Diagram l W)
    (hN : N.StronglyTreeChild) (hM : M.StronglyTreeChild)
    (h : N.edgeRepresentation = M.edgeRepresentation) : N.PhyloIso M

end Phylogenetics.EdgeMu.Diagram
