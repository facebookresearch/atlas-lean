# Unique least resolved common refinement

This page concerns rooted phylogenetic trees on one common leaf set whose clusters, taken together, form a hierarchy. It asks which tree carries exactly the union of their clusters, and how resolved that tree is.

**Setting.** A rooted phylogenetic tree $T$ on leaf set $L$ (every inner vertex has at least two children) is identified with its hierarchy $\mathcal H(T)=\{L(T(v)):v\in V(T)\}$ of clusters, where $V(T)$ is the vertex set of $T$ and $L(T(v))$ is the set of leaves below the vertex $v$. A tree $T$ *refines* $T'$ if $\mathcal H(T')\subseteq\mathcal H(T)$; a *common refinement* of $T_1,\dots,T_k$ refines each of them. A set system is a *hierarchy* if any two members are nested or disjoint. *Contracting* an inner edge $e$ of $T$ merges its two end vertices into one vertex; the resulting tree is written $T_e$.

**Lemma.** If $T_1,\dots,T_k$ have a common leaf set $L$ and $\mathcal H=\bigcup_{i=1}^k\mathcal H(T_i)$ is a hierarchy, there is a unique tree $T$ with $\mathcal H(T)=\mathcal H$, and it is least resolved: contracting any edge of $T$ yields a tree $T_e$ with $\mathcal H(T_e)\subsetneq\mathcal H(T)$. The trees have a common refinement iff $\mathcal H$ is a hierarchy.

## Depends on

- [Hierarchy on a finite set](../splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md)

## Proof depends on

- [Hierarchy on a finite set](../splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md)

## Sources

- David Schaller, Marc Hellmuth, Peter F. Stadler, "A Simple Linear-Time Algorithm for the Common Refinement of Rooted Phylogenetic Trees on a Common Leaf Set", arXiv:2107.00072: Section "Theory", subsection "Notation and Preliminaries", Lemma lem:leastresolved (unique least resolved tree). <https://doi.org/10.48550/arXiv.2107.00072>
