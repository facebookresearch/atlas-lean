/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Set.Basic

/-! # Interleaved breakpoint clusters -/

@[expose] public section

namespace WantedExt.Biology.InterleavedBreakpointsWanted

/-- Two breakpoint intervals are nested if either closed interval contains the other. -/
def Nested {α ι : Type*} [LinearOrder α] (a b : ι → α) (u v : ι) : Prop :=
  Set.Icc (a u) (b u) ⊆ Set.Icc (a v) (b v) ∨
    Set.Icc (a v) (b v) ⊆ Set.Icc (a u) (b u)

/-- For a finite nonempty family of intrachromosomal structural variants on one chromosome,
with ordered breakpoints `a v < b v` and closed intervals `[a v, b v]`, construct the
interleaving graph and select one of its largest connected components. Adjacency is exactly
strict alternation of the two pairs of breakpoints, in either order. Nesting is containment
of either closed interval in the other, as specified by `Nested`.

The clusters are whole connected components, including isolated vertices. Their sizes count
variants, and the selected component has at least as many variants as every other component.
Finiteness and nonemptiness permit selecting an actual maximum; ties are allowed. The minimum
cluster size for a call is left to the calling criteria. This specifies the page's strict,
unpadded interval model. Interleaving alone does not determine the generating mechanism or
constitute a complete chromothripsis call.

Sources: I. Cortés-Ciriano et al., "Comprehensive analysis of chromothripsis in 2,658 human
cancers using whole-genome sequencing", Nature Genetics 52 (2020), 331–341, Fig. 1 and Methods,
"Characterization of chromothripsis events using ShatterSeek",
https://doi.org/10.1038/s41588-019-0576-7; ShatterSeek tutorial, §2.1,
"Detection of clusters of interleaved SVs",
https://github.com/parklab/ShatterSeek/blob/master/inst/tutorial/tutorial.pdf. -/
public def_wanted interleavedBreakpointClusters {α ι : Type*} [LinearOrder α]
    [Finite ι] [Nonempty ι] (a b : ι → α) (hab : ∀ v : ι, a v < b v) :
    Σ G : {G : SimpleGraph ι // ∀ u v : ι, G.Adj u v ↔
      (a u < a v ∧ a v < b u ∧ b u < b v) ∨
        (a v < a u ∧ a u < b v ∧ b v < b u)},
      {C : G.val.ConnectedComponent //
        ∀ D : G.val.ConnectedComponent, D.supp.ncard ≤ C.supp.ncard}

end WantedExt.Biology.InterleavedBreakpointsWanted
