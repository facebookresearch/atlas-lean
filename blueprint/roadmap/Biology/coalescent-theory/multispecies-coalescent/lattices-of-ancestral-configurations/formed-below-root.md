# Lineages formed below the root of the species tree

Let $t$ be a planar rooted binary
tree, the common labeled topology of a species tree $S$ and of a gene tree $G$ with one gene copy
per species, and let $R$ be a realization of $G$ in $S$, that is, a matching coalescent history of
the shape of $t$ (`MatchingCoalescentHistory`). The lineage of the gene tree above its node $x$ is
formed strictly below the root of the species tree when $x$ is a leaf, or $x$ is an internal node
placed on a branch other than the root branch (`MatchingCoalescentHistory.branch`). This reading
assumes that the root of the topology is internal; for a single leaf, whose root is that leaf and
has nothing below it, the condition holds formally for the root address.
