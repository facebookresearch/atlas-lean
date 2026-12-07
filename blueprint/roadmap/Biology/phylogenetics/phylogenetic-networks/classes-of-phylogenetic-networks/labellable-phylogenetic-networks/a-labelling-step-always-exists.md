# A labelling step always exists

This page looks at a rooted phylogenetic network that is partly labelled: all of its leaves, and possibly some other vertices, carry labels. It asks whether the labelling can always take one more step, by finding an unlabelled vertex that is ready to be labelled.

**Networks.** A rooted phylogenetic network on $n$ leaves is a finite directed acyclic graph with a single root (in-degree $0$) and $n$ leaves (out-degree $0$, in-degree $1$) labelled by $[n] = \{1, \dots, n\}$. Internal vertices may have any non-zero in- and out-degree. Let $N$ be such a network. The *children* of a vertex $x$ are the vertices $y$ of $N$ with an arc from $x$ to $y$.

**Labelling steps.** Suppose that some vertices of $N$ carry labels, including all leaves. A *labelling step* labels an unlabelled vertex all of whose children are already labelled.

**Lemma.** Let $N$ be a network with some vertices labelled, including all leaves. A labelling step is always available: if some vertex is unlabelled, then some unlabelled vertex has all of its children labelled.

## Expansion

For existence of a step, take an unlabelled vertex and follow unlabelled vertices downward. The length of the longest path to a leaf strictly decreases along the way and is at least $1$ for unlabelled vertices, so the walk stops at an unlabelled vertex whose children are all labelled.

## Sources

- A. Francis, M. Steel, "Labellable phylogenetic networks", Bulletin of Mathematical Biology 85 (2023) 46, Lemma 3.2, <https://doi.org/10.1007/s11538-023-01157-0> (PMC10129972).
