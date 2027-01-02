# Splits, compatibility, ultrametrics and UPGMA

## Hierarchies

- [Hierarchy on a finite set](is-hierarchy.md)
- [A binary hierarchy is a hierarchy](is-hierarchy-2.md)
- [Pairwise nested-or-disjoint clusters form a hierarchy](is-hierarchy-completion.md)
- [Hierarchies are refined by binary trees](exists-is-binary-hierarchy-superset.md)
- [Number of members of a binary hierarchy](card-add-one.md)

## Splits and compatibility

- [Compatible splits](compatible.md)
- [Symmetry of split compatibility](symm.md)
- [Compatibility is unchanged by complementing the first split](compatible-compl-left.md)
- [Compatibility is unchanged by complementing the second split](compatible-compl-right.md)
- [Compatible clusters are nested or disjoint](compatible-iff-nested-or-disjoint.md)
- [Four-gamete condition for binary characters](four-gametes.md)
- [Split of a binary character](char-split.md)
- [The four-gamete test](compatible-iff-not-four-gametes.md)
- [Split decomposition](split-decomposition/README.md)

## Splits of unrooted binary trees

- [Split set of a tree computed from a leaf](split-set.md)
- [Clusters seen from a leaf omit that leaf](not-mem-of-mem-cluster-set.md)
- [Side of a tree edge containing a vertex](edge-side.md)
- [Edge splits of a tree](edge-splits.md)
- [The two sides of a tree edge are complementary](compl-edge-side.md)
- [Clusters seen from a leaf are edge sides](cluster-eq-edge-side.md)
- [Split set from any leaf equals the edge splits](split-set-eq-edge-splits.md)
- [The split set does not depend on the leaf used to compute it](split-set-eq-split-set.md)
- [Splits computed from a leaf are pairwise compatible](compatible-of-mem-split-set.md)
- [Edge splits of a tree are pairwise compatible](compatible-of-mem-edge-splits.md)
- [Splits-equivalence theorem](splits-equivalence.md)
- [Perfect phylogeny for a binary character matrix](is-perfect-phylogeny.md)
- [Perfect phylogeny and the four-gamete condition](exists-perfect-phylogeny-iff.md)

## The Robinson–Foulds distance

- [Robinson–Foulds distance](rf-dist.md)
- [Robinson–Foulds distance as half the split symmetric difference](two-mul-rf-dist.md)
- [Robinson–Foulds distance is independent of the base leaf](rf-dist-eq-rf-dist.md)
- [Robinson–Foulds distance from a tree to itself is zero](rf-dist-self.md)
- [Symmetry of the Robinson–Foulds distance](rf-dist-comm.md)
- [Triangle inequality for the Robinson–Foulds distance](rf-dist-triangle.md)
- [Robinson–Foulds distance vanishes exactly on isomorphic trees](rf-dist-eq-zero-iff.md)
- [Isomorphism invariance of the Robinson–Foulds distance](rf-dist-congr.md)
- [Maximum of the Robinson–Foulds distance](rf-dist-le.md)
- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)
- [Counting internal vertices of a leaf-labelled tree](counting-internal-vertices-of-a-leaf-labelled-tree.md)
- [Clades distinguish vertices in a rooted tree without unary vertices](clades-distinguish-vertices-in-a-rooted-tree-without-unary-vertices.md)
- [Postorder numbering turns clades into intervals](postorder-leaf-numbering-turns-clades-into-intervals.md)
- [Rooting two unrooted trees at a common leaf](rooting-two-unrooted-trees-at-a-common-leaf.md)
- [Cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md)
- [Cluster table of a rooted tree](cluster-table-of-a-rooted-tree.md)
- [Shared clades found by a traversal of the second tree](shared-clades-found-by-a-traversal-of-the-second-tree.md)
- [Day's linear-time Robinson–Foulds algorithm](day-s-linear-time-robinson-foulds-algorithm.md)

## Majority-rule consensus and bootstrap support

- [Majority splits of a family of trees](majority-splits.md)
- [Majority splits are compatible](nested-or-disjoint-of-mem-majority-split.md)
- [The majority-rule consensus tree](exists-tree-majority-splits-subset.md)
- [Bootstrap support](bootstrap-support.md)
- [Bootstrap support lies in the unit interval](bootstrap-support-mem-icc.md)
- [Bootstrap support above one half means a majority split](one-half-lt-bootstrap-support-iff.md)

## Ultrametrics and UPGMA

- [Ultrametric on taxa](is-ultrametric.md)
- [Metric of a dated rooted tree](is-dated-tree-metric.md)
- [Ultrametrics satisfy the four-point condition](four-point-condition.md)
- [Every ultrametric is a tree metric](is-tree-metric.md)
- [Ultrametrics are dated tree metrics](is-ultrametric-iff-is-dated-tree-metric.md)
- [Average linkage between clusters](avg-dist.md)
- [Merging two clusters averages their rows](avg-dist-union-left.md)
- [Merging two clusters averages their columns](avg-dist-union-right.md)
- [States reachable by UPGMA](upgma-reaches.md)
- [UPGMA is exact on ultrametrics](upgma-exact.md)
- [UPGMA always completes](exists-upgma-reaches-univ.md)

## Rooted triplets, quartets and BUILD

- [Rooted triplet](triplet.md)
- [Cluster system displaying a triplet](displays-triplet.md)
- [Cut in the Aho graph](has-aho-cut.md)
- [A rooted binary tree is determined by its triplets](eq-of-displays-triplet-iff.md)
- [Correctness of BUILD](build-spec.md)
- [Tree displaying a quartet](displays-quartet.md)
- [An unrooted binary tree is determined by its quartets](iso-of-displays-quartet-iff.md)
- [Linear independence and characterization of the canonical split summands](split-decomposition-of-a-metric-bandelt-dress-canonical-decomposition.md)
- [Consistency of Neighbor-Net on circular distances](consistency-of-neighbor-net-on-circular-distances.md)
- [Bounded-state perfect phylogeny](bounded-state-perfect-phylogeny/README.md)
