# Bijection for non-degenerate labellable networks

This page asks which expanding covers correspond to labellable phylogenetic networks with no degenerate vertex. It uses a condition that is read off from the cover when its sets are listed in labelling order.

**Networks.** A rooted phylogenetic network on $n$ leaves is a finite directed acyclic graph with a single root (in-degree $0$) and $n$ leaves (out-degree $0$, in-degree $1$) labelled by $[n] = \{1, \dots, n\}$. Internal vertices may have any non-zero in- and out-degree. Vertices are *siblings* if they share a parent. An internal vertex is *degenerate* if its in- and out-degree are both $1$, or both greater than $1$, and $N$ is *non-degenerate* if it has no degenerate vertex.

**Labelling algorithm.** Order finite sets of integers by $A \prec B$ if $A \subseteq B$ or $\min A \setminus (A \cap B) < \min B \setminus (A \cap B)$. Starting with the leaves labelled $1, \dots, n$, repeatedly choose the $\prec$-minimal set of labelled sibling vertices whose common parent is still unlabelled, and give that parent the next unused integer $n+1, n+2, \dots$ until every non-root vertex is labelled. A network is *labellable* if this procedure is well defined, i.e. every set of labelled siblings selected has a unique parent.

**Covers.** The sets of sibling labels of a labelled network form a *cover* $C$ of $[m]$, a set of non-empty subsets of $[m]$ whose union is $[m]$. Write $|C|$ for the number of sets in $C$. If $C$ comes from a network on $n$ leaves, then $n = m - |C| + 1$. For a cover $C$ of $[m]$, put $n = m - |C| + 1$. Then $C$ is *expanding* if (1) no element of $[n]$ is repeated in $C$, and (2) for each $i = 1, \dots, |C|$, $C$ contains at least $i$ subsets of $[n + i - 1]$.

**Order condition.** List the sets of $C$ in *labelling order*: $C_i$ is the $\prec$-minimal set of $C \setminus \{C_1, \dots, C_{i-1}\}$ contained in $[n + i - 1]$. The cover satisfies the *order condition* if, for each $i$ with $1 \le i < |C|$, $|C_i| > 1$ implies that $n + i$ appears at most once in $C$, and $|C_i| = 1$ implies that $n + i$ appears more than once. The last set $C_{|C|}$ is not constrained, because its parent is the unlabelled root, which is not an internal vertex.

**Theorem.** Non-degenerate labellable networks are in bijection with expanding covers that satisfy the order condition.

The labelling order is built in time linear in $|C|$, and the whole check takes at most cubic time.

## Expansion

In the cover, the in-degree of label $k$ is the number of sets containing it and the out-degree is $|C_i|$ when $k = n + i$. Non-degeneracy says each internal vertex has in-degree $1$ or out-degree $1$ but not both, which is exactly the order condition. Example: $C = \{\{2\}, \{5\}, \{1,6\}, \{4,8\}, \{3,6,9\}, \{10\}, \{7,11\}, \{8,12\}\}$ is an expanding cover of $[12]$ with $n = 5$. It fails the order condition at $C_6 = \{10\}$, because $11$ appears only once, and the vertex labelled $11$ is a degenerate vertex of in- and out-degree $1$.

## Sources

- A. Francis, M. Steel, "Labellable phylogenetic networks", Bulletin of Mathematical Biology 85 (2023) 46, Section 5, Theorem 5.1, <https://doi.org/10.1007/s11538-023-01157-0> (PMC10129972).
