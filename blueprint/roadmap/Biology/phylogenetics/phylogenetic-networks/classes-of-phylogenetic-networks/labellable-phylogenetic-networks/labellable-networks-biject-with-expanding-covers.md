# Labellable networks biject with expanding covers

This page asks which covers of finite sets arise as the sets of sibling labels of labellable phylogenetic networks. It also asks whether a labellable network can be recovered from its cover.

**Networks.** A rooted phylogenetic network on $n$ leaves is a finite directed acyclic graph with a single root (in-degree $0$) and $n$ leaves (out-degree $0$, in-degree $1$) labelled by $[n] = \{1, \dots, n\}$. Internal vertices may have any non-zero in- and out-degree. Vertices are *siblings* if they share a parent.

**Labelling algorithm.** Order finite sets of integers by $A \prec B$ if $A \subseteq B$ or $\min A \setminus (A \cap B) < \min B \setminus (A \cap B)$. Starting with the leaves labelled $1, \dots, n$, repeatedly choose the $\prec$-minimal set of labelled sibling vertices whose common parent is still unlabelled, and give that parent the next unused integer $n+1, n+2, \dots$ until every non-root vertex is labelled. A network is *labellable* if this procedure is well defined, i.e. every set of labelled siblings selected has a unique parent.

**Covers.** The sets of sibling labels of a labelled network form a *cover* $C$ of $[m]$, a set of non-empty subsets of $[m]$ whose union is $[m]$. Here every non-root vertex carries a label in $[m]$, and $|C|$ is the number of sets in $C$. A label that appears in two or more sets of $C$ marks a reticulation. If $C$ comes from a network on $n$ leaves, then $n = m - |C| + 1$.

**Expanding covers.** Given $n$, a cover $C$ of $[m]$ is *expanding* if $m = n + |C| - 1$, (1) no element of $[n]$ is repeated in $C$, and (2) for each $i = 1, \dots, |C|$, $C$ contains at least $i$ subsets of $[n + i - 1]$.

**Theorem.** Labellable phylogenetic networks on $n$ leaves are in bijection with expanding covers, via the cover of sibling sets in one direction and a deterministic reconstruction in the other.

## Expansion

The cover of a network on $n$ leaves satisfies $m = n + |C| - 1$ by the vertex count. Leaves have one parent, which gives property (1). Property (2) holds because at step $i$ the selected sibling set lies in $[n + i - 1]$ and differs from the $i - 1$ sets used before. Conversely, an expanding cover is turned into a network by repeatedly taking the next set in labelling order (the $\prec$-minimal remaining set contained in $[n + i - 1]$), creating a parent with the next label and adding arcs to the members. Finiteness and the expanding property keep the process going until a single unlabelled root remains. Example: $C = \{\{2\}, \{5\}, \{1,6\}, \{4,8\}, \{3,6,9\}, \{10\}, \{7,11\}, \{8,12\}\}$ is an expanding cover of $[12]$ with $n = 12 - 8 + 1 = 5$.

## Sources

- A. Francis, M. Steel, "Labellable phylogenetic networks", Bulletin of Mathematical Biology 85 (2023) 46, Theorem 4.4, <https://doi.org/10.1007/s11538-023-01157-0> (PMC10129972).
