# The root ancestral configuration of a realization

Let $R$ be a realization of a gene
tree $G$ in a species tree $S$ with the same labeled topology $t$, a matching coalescent history
of the shape of $t$ (`MatchingCoalescentHistory`). Its root ancestral
configuration is the set of gene lineages present just below the root of $S$, each named by the
address of its immediate descendant node of $G$: the nodes $x$ of $G$ other than its root whose
lineage is formed below the root of $S$ (`FormedBelowRoot`) while the parent of $x$
is not, that is, is placed on the root branch. For a single leaf, which has no node other than its
root, it is empty.
