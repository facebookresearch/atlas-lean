# BUILD returns the least resolved refinement

This page relates the least resolved common refinement of rooted phylogenetic trees on a common leaf set to the BUILD algorithm, run on all rooted triples that the input trees display.

**Setting.** A rooted phylogenetic tree $T$ on leaf set $L$ (every inner vertex has at least two children) is identified with its hierarchy $\mathcal H(T)=\{L(T(v)):v\in V(T)\}$ of clusters, where $V(T)$ is the vertex set of $T$ and $L(T(v))$ is the set of leaves below the vertex $v$. A tree $T$ *refines* $T'$ if $\mathcal H(T')\subseteq\mathcal H(T)$; a *common refinement* of $T_1,\dots,T_k$ refines each of them. A set system is a *hierarchy* if any two members are nested or disjoint. A (rooted) *triple* $xy|z$ is a binary tree on the three leaves $x,y,z$; a tree $T$ *displays* $xy|z$ if some cluster $C\in\mathcal H(T)$ has $x,y\in C$ and $z\notin C$. The *BUILD algorithm* (Aho et al.) takes a set $\mathcal R$ of triples on $L$, decides whether some tree displays every triple in $\mathcal R$ and, if so, returns such a tree $\mathrm{BUILD}(\mathcal R,L)$.

**Lemma.** If $T_1,\dots,T_k$ have a common leaf set $L$ and a common refinement, and $T$ is the tree with $\mathcal H(T)=\bigcup_{i=1}^k\mathcal H(T_i)$, then $T$ is also the output of the BUILD algorithm on the union of the triples displayed by the $T_i$.

## Expansion

The naive route through BUILD on all displayed triples costs at least $O(k|L|^2)$.

## Depends on

- [Hierarchy on a finite set](../splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Unique least resolved common refinement](unique-least-resolved-common-refinement.md)

## Proof depends on

- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Unique least resolved common refinement](unique-least-resolved-common-refinement.md)

## Sources

- David Schaller, Marc Hellmuth, Peter F. Stadler, "A Simple Linear-Time Algorithm for the Common Refinement of Rooted Phylogenetic Trees on a Common Leaf Set", arXiv:2107.00072: Section "Theory", subsection "Notation and Preliminaries", Lemma lem:Aho (least resolved common refinement equals BUILD output). <https://doi.org/10.48550/arXiv.2107.00072>
