# Dress's tight span theorem

Every finite metric space embeds in a smallest injective metric space, its tight span; the metric is a tree metric exactly when the tight span is a metric tree, which gives a geometric explanation of the four-point condition.

Let $(X,d)$ be a finite metric space. Its tight span is the set $T(d)$ of functions $f:X\to\mathbb R$ such that $f(x)=\max_{y\in X}\big(d(x,y)-f(y)\big)$ for every $x\in X$, with the metric $\lVert f-g\rVert_\infty$, and $X$ maps into $T(d)$ by $x\mapsto h_x=d(x,\cdot)$.

**Theorem (Dress, 1984).** Under the hypotheses above, $x\mapsto h_x$ is an isometric embedding, $T(d)$ is an injective (hyperconvex) metric space containing no proper injective subspace containing the image of $X$, and

$$
T(d)\ \text{is a metric tree}\iff d(w,x)+d(y,z)\le\max\{d(w,y)+d(x,z),\ d(w,z)+d(x,y)\}\ \ \text{for all }w,x,y,z\in X .
$$

More generally the combinatorial dimension of $T(d)$ is controlled by the split structure of $d$, which is the starting point of split decomposition.

## Depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)

## Proof depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)
- [Buneman split index and split weights of a tree metric](../../distance-methods/neighbor-joining/buneman-split-index-and-split-weights-of-a-tree.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the tight span as the set of minimal functions f with f(x)+f(y) >= d(x,y).
2. Injectivity/hyperconvexity and uniqueness of the tight span.
3. Four-point condition iff tight span is an R-tree; combinatorial dimension.

## Sources

- [A. W. M. Dress, *Trees, tight extensions of metric spaces, and the cohomological dimension of certain groups: A note on combinatorial properties of metric spaces*, Advances in Mathematics (1984)](https://doi.org/10.1016/0001-8708(84)90029-X)
