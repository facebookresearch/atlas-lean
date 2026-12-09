# Reduced trees are equal iff their triples agree

This page compares two partially labelled trees on the same label set through their reductions. It asks when reducing them gives the same phylogenetic tree, in terms of the rooted triples they induce on three labels.

A *partially labelled tree* (partially leaf-labelled tree) on a label set $S$ is a rooted tree, possibly with elementary nodes (nodes of out-degree 1), in which each element of $S$ labels exactly one leaf and the other leaves are unlabelled. Write $\tilde T$ for the reduced tree of such a tree $T$: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes. On three different labels $x,y,z$ a tree induces the rooted triple $((x,y),z)$ when some node is an ancestor of $x$ and $y$ but not of $z$ (likewise for the other pairs), and the unresolved triple on $x,y,z$ when no node separates two of these labels from the third.

**Lemma.** On a label set $S$, two partially labelled trees have the same reduction iff they induce the same rooted triple on every three labels; that is, for partially labelled trees $T_1, T_2$ on $S$, $\tilde T_1 = \tilde T_2$ exactly when $T_1$ and $T_2$ induce the same triple on each set of three different labels of $S$.

## Depends on

- [Rooted triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/triplet.md)

## Proof depends on

None.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 1, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
