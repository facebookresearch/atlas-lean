# Labellable means injective child-set map

This page asks which rooted phylogenetic networks can have their internal vertices labelled by the deterministic labelling algorithm below. It gives a structural test for this in terms of the sets of children of the vertices.

**Networks.** A rooted phylogenetic network on $n$ leaves is a finite directed acyclic graph with a single root (in-degree $0$) and $n$ leaves (out-degree $0$, in-degree $1$) labelled by $[n] = \{1, \dots, n\}$. Internal vertices may have any non-zero in- and out-degree. Let $N$ be such a network. Write $c_N(x)$ for the set of children of $x$, that is, the vertices $y$ of $N$ with an arc from $x$ to $y$. Vertices are *siblings* if they share a parent.

**Labelling algorithm.** Order finite sets of integers by $A \prec B$ if $A \subseteq B$ or $\min A \setminus (A \cap B) < \min B \setminus (A \cap B)$. Starting with the leaves labelled $1, \dots, n$, repeatedly choose the $\prec$-minimal set of labelled sibling vertices whose common parent is still unlabelled, and give that parent the next unused integer $n+1, n+2, \dots$ until every non-root vertex is labelled. A network is *labellable* if this procedure is well defined, i.e. every set of labelled siblings selected has a unique parent.

**Theorem.** $N$ is labellable if and only if $c_N(x) \ne c_N(y)$ for all distinct non-leaf vertices $x, y$, i.e. iff $c_N$ is injective.

## Expansion

A labelling step is always available, by [A labelling step always exists](a-labelling-step-always-exists.md). Uniqueness fails exactly when two candidate parents share a child set, since $\prec$ cannot separate them.

## Sources

- A. Francis, M. Steel, "Labellable phylogenetic networks", Bulletin of Mathematical Biology 85 (2023) 46, Theorem 3.3, <https://doi.org/10.1007/s11538-023-01157-0> (PMC10129972).
