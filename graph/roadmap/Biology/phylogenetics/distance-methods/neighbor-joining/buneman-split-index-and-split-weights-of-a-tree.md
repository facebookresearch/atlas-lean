# Buneman split index and split weights of a tree metric

Let $X$ be a finite set with $|X|\ge2$ and let $T$ be an $X$-tree: a finite tree with a map $\iota$ from $X$ to its vertices whose image contains every vertex of degree at most $2$. Give each edge $e$ of $T$ a length $w(e)$, positive on every internal edge, and let $d(x,y)$ be the total length of the path from $\iota(x)$ to $\iota(y)$, a [tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md). Deleting an edge $e$ leaves two components and induces the split of $X$ into the taxa of each component. For a bipartition $A\mid B$ of $X$ ($A,B$ nonempty, disjoint, $A\cup B=X$) the **Buneman index** is

$$\beta(A\mid B)=\min_{\substack{a,a'\in A\\ b,b'\in B}}\tfrac12\bigl(d(a,b)+d(a',b')-d(a,a')-d(b,b')\bigr),$$

where $a=a'$ and $b=b'$ are allowed. Then:

- if $A\mid B$ is the split induced by an edge $e$ of $T$, then $\beta(A\mid B)=w(e)$;
- otherwise $\beta(A\mid B)\le0$.

For example, on a star tree with three leaves $x,y,z$ and pendant lengths $w_x,w_y,w_z$, $\beta(\{x\}\mid\{y,z\})=w_x$; on the quartet tree $ab\mid cd$ with internal length $\ell>0$, the non-split $\{a,c\}\mid\{b,d\}$ has $\beta\le-\ell<0$.

## Depends on

- [Tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md)
- [Taxa on one side of a tree edge](side.md)
- [Family of edge sides in both orientations](side-splits.md)

## Proof depends on

- [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md)
- [Tree metrics satisfy the four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/four-point-condition-2.md)
- [Complementary sides of a tree edge](side-swap.md)
- [Compatibility of the splits of two tree edges](side-compat.md)
- [Split decomposition of path lengths over oriented edges](dist-eq-sum-darts.md)
- [A leaf in each branch at a vertex of a finite tree](../../../../GraphTheory/paths-cycles-connectivity/trees/tree-tripod/ftt-leaf-in-neighbor-branch.md)
- [Separation of distinct neighbours after deletion of all edges at a vertex](../../../../GraphTheory/paths-cycles-connectivity/trees/tree-tripod/ftt-neighbors-separated.md)
- [Concatenation of paths meeting only at their common endpoint](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/is-path-append-of-is-path.md)

## Expansion

A proof page must establish the following.

- **Path lengths.** Let $P$ be the path from $\iota(a)$ to $\iota(a')$ and $Q$ the path from $\iota(b)$ to $\iota(b')$. If $P$ and $Q$ are vertex-disjoint, the expression under the minimum equals the length of the joining path that meets $P$ and $Q$ only at its endpoints. If $P$ and $Q$ meet, the expression is at most $0$.
- **Spanning-subtree criterion.** A bipartition $A\mid B$ is an edge split exactly when the subtrees spanned by $\iota(A)$ and $\iota(B)$ are vertex-disjoint. In that case the inducing edge $e$ is the unique edge joining them.
- The two worked examples above: pendant weights are recovered on a three-leaf tree, and a non-split bipartition of a four-leaf tree has nonpositive index.

## Sources

- P. Buneman, *The recovery of trees from measures of dissimilarity*, in Mathematics in the Archaeological and Historical Sciences, Edinburgh University Press (1971), 387–395 (Buneman index).
- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003) (split systems).
