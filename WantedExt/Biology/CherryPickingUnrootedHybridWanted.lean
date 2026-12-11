/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CherryPickingUnrootedHybrid
public import Domains.Biology.ComputationalBiology.TBRDistanceShared

/-!
# Cherry picking and the unrooted hybrid number

The network and the sequence are independent witnesses. Their costs are, respectively, the
cycle rank of the graph and the number of (C2) cuts in a legal reduction trace. The two witness
bounds are stated separately from the optimum equality. All forest statements include the
one-taxon case. The TBR statement pairs each graph in the existing TBR metric with a drawing
of that very tree, not with an arbitrary drawing on the same taxa.

Sources: K. T. Huber, S. Linz and V. Moulton, *Cherry picking in forests: A new characterization
for the unrooted hybrid number of two phylogenetic trees*, doi:10.46298/dmtcs.11633,
arXiv:2212.08145, Theorems 4.1, 4.2, 4.5 and 6.1.
-/

@[expose] public section

namespace WantedExt.Biology.CherryPickingUnrootedHybrid

open Phylogenetics.CherryPicking
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted (tbrDist)

variable {X : Type} [Fintype X] [DecidableEq X]

/-- For two unrooted binary forests on the same finite nonempty taxon set `X`, each label
occurring exactly once in each forest, the minimum reticulation number of a simple network
on `X` displaying both equals the minimum number of cuts in a cherry-picking sequence.
The images of distinct components within each forest must be vertex-disjoint; the two
forests' images need not be disjoint from each other. A final isolated leaf incurs no cut.

Sources: K. T. Huber, S. Linz and V. Moulton, doi:10.46298/dmtcs.11633, Theorem 4.1. -/
public theorem_wanted hybridNumber_eq_minimumWeight (F G : Drawing X) :
    Nonempty X → labels F = (Finset.univ : Finset X).val →
      labels G = (Finset.univ : Finset X).val →
      hybridNumber F G = minimumWeight Finset.univ F G

/-- For two unrooted binary forests with the same finite nonempty set of taxa, each appearing
once in each forest, every legal sequence with reductions `xs` and final leaf `z` yields a
simple network on the same taxa displaying both forests. Its reticulation number is at most
the number of cut steps in `xs`. This bounds the rank; it need not increase at each cut.

Sources: K. T. Huber, S. Linz and V. Moulton, doi:10.46298/dmtcs.11633, Theorem 4.5. -/
public theorem_wanted exists_network_of_picking (F G : Drawing X) :
    Nonempty X → labels F = (Finset.univ : Finset X).val →
      labels G = (Finset.univ : Finset X).val →
      ∀ xs z, Picking Finset.univ F G xs z → ∃ N : Network X, ∃ A B,
        N.ForestImage F A ∧ N.ForestImage G B ∧ N.reticulation ≤ xs.countP Prod.snd

/-- If a simple unrooted binary network on a finite nonempty taxon set displays both forests,
with each taxon occurring exactly once in each forest, there is a cherry-picking sequence for
them with at most as many cut steps as the network's reticulation number. Each forest has its
own image in the network; the images may overlap.

Sources: K. T. Huber, S. Linz and V. Moulton, doi:10.46298/dmtcs.11633, Theorem 6.1. -/
public theorem_wanted exists_picking_of_network (F G : Drawing X) :
    Nonempty X → labels F = (Finset.univ : Finset X).val →
      labels G = (Finset.univ : Finset X).val →
      ∀ N : Network X, ∀ A B, N.ForestImage F A → N.ForestImage G B →
        ∃ xs z, Picking Finset.univ F G xs z ∧ xs.countP Prod.snd ≤ N.reticulation

/-- For two unrooted binary phylogenetic trees `T,T'` on the same finite nonempty set of taxa,
their TBR distance equals the minimum number of cuts for their one-component forest drawings.
Each drawing has every label exactly once and has a label-preserving image spanning the whole
of its respective graph tree. The graph type used by `tbrDist` labels degree-one vertices;
the one-vertex tree with a degree-zero leaf is not an input of that metric.

Sources: K. T. Huber, S. Linz and V. Moulton, doi:10.46298/dmtcs.11633, Theorem 4.2;
L. van Iersel et al., *Algorithmica* 80 (2018), 2993–3022, Theorem 3. -/
public theorem_wanted tbrDist_eq_minimumWeight (T T' : UnrootedBinaryTree X)
    (t t' : PlaneTree X) :
    Nonempty X → t.leaves = (Finset.univ : Finset X).val →
      t'.leaves = (Finset.univ : Finset X).val →
      (Network.ofTree T).ComponentImage t Set.univ →
      (Network.ofTree T').ComponentImage t' Set.univ →
      tbrDist T T' = minimumWeight Finset.univ {t} {t'}

end WantedExt.Biology.CherryPickingUnrootedHybrid
