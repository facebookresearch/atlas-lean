# Leaf count of a network from its cover

This page relates the number of leaves of a labelled phylogenetic network to the number of sets in the cover formed by its sets of sibling labels. It does this by counting the vertices of the network in two ways.

**Networks.** A rooted phylogenetic network on $n$ leaves is a finite directed acyclic graph with a single root (in-degree $0$) and $n$ leaves (out-degree $0$, in-degree $1$) labelled by $[n] = \{1, \dots, n\}$. Internal vertices may have any non-zero in- and out-degree. Vertices are *siblings* if they share a parent.

**Labelling.** Starting with the leaves labelled $1, \dots, n$, the labelling algorithm repeatedly chooses a set of labelled sibling vertices whose common parent is still unlabelled, and gives that parent the next unused integer $n+1, n+2, \dots$ until every non-root vertex is labelled. So every vertex except the root carries a unique label in $[m] = \{1, \dots, m\}$, where $m$ is the largest label used.

**Covers.** The sets of sibling labels of a labelled network form a *cover* $C$ of $[m]$, a set of non-empty subsets of $[m]$ whose union is $[m]$. Write $|C|$ for the number of sets in $C$. A label that appears in two or more sets of $C$ marks a reticulation.

**Lemma.** Let $C$ be a cover of $[m]$. If $C$ comes from a network on $n$ leaves, then $n = m - |C| + 1$.

## Expansion

The vertex count gives $n + |C| = m + 1$: there are $|C|$ non-leaf vertices and every vertex except the root carries a label in $[m]$.

## Sources

- A. Francis, M. Steel, "Labellable phylogenetic networks", Bulletin of Mathematical Biology 85 (2023) 46, Lemma 4.1, <https://doi.org/10.1007/s11538-023-01157-0> (PMC10129972).
