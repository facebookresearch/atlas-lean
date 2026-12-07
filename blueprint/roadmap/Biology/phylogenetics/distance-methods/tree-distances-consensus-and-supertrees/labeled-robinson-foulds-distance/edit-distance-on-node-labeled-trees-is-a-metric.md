# Edit distance on node-labeled trees is a metric

This page is about trees whose internal nodes carry labels. Such trees are edited by edge contractions, node extensions and node flips. The page asks whether the minimum number of edits between two trees of one type behaves as a distance.

Let $\mathcal{L}$ be a leaf set and $\Lambda$ a finite label set. In a tree on $\mathcal{L}$, the leaves (nodes of degree one) are in one-to-one correspondence with $\mathcal{L}$. The other nodes are internal and have degree at least 3, except a root of degree at least 2 when the tree is rooted. A tree is **labeled** if each internal node $x$ carries $\lambda(x) \in \Lambda$. An edge that joins two internal nodes is an internal edge. For an internal node $x$, $\mathrm{Ch}(x)$ is its set of children. In an unrooted tree, the children of $x$ are all nodes adjacent to $x$. An internal node other than the root is binary if it has degree 3, and a root is binary if it has degree 2. Any other internal node is non-binary. The edit operations are:

- **contraction** of an internal edge $\{x,y\}$ with $\lambda(x) = \lambda(y)$, identifying $x$ and $y$;
- **extension** of a non-binary node $x$ along a proper subset $X \subsetneq \mathrm{Ch}(x)$ of its children with $|X| \ge 2$, creating a new child $y$ of $x$ adopting $X$, with $\lambda(y) = \lambda(x)$;
- **flip** of a node $x$ to a label $\lambda' \in \Lambda$ with $\lambda' \ne \lambda(x)$.

Trees of a fixed type are either all rooted or all unrooted. For two such trees $T_1, T_2$, $\delta(T_1, T_2)$ is the minimum length of a sequence of edit operations that transforms $T_1$ into $T_2$. A function $d$ is a metric if three conditions hold. First, $d(T_1,T_2) \ge 0$, with equality only when $T_1 = T_2$. Second, $d(T_1,T_2) = d(T_2,T_1)$. Third, $d(T_1,T_3) \le d(T_1,T_2) + d(T_2,T_3)$.

**Lemma.** On labeled trees of a fixed type, the minimum length $\delta(T_1, T_2)$ of an edit sequence from $T_1$ to $T_2$ is a metric.

## Depends on

- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

None.

## Expansion

Every operation has an inverse of the same kind (contraction and extension undo each other, a flip is undone by a flip), so $\delta$ is symmetric; it is zero only on identical trees, and concatenating paths gives the triangle inequality.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk, M. Lafond and G. Lobinska, "A generalized Robinson–Foulds distance for labeled trees", BMC Genomics 21 (Suppl 10) (2020), Lemma 2, <https://doi.org/10.1186/s12864-020-07011-0>, PMCID: PMC7677779.
