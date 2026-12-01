# Number of expanded nodes of an exploration tree

Let $K \ge 1$ be an integer and $t \ge 0$. An [exploration tree](exploration-trees.md) obtained from $\{(0, 0)\}$ by $t$
expansions of leaves, for the branching factor $K$, has exactly $t$ [expanded nodes](expanded-nodes.md).

## Proof

A node $(g + 1, j)$ is a child of at most one node $(g, i)$, called its *parent* when it exists: $Ki + k = Ki' + k'$
with $0 \le k, k' \le K - 1$ forces $i = i'$, as $Ki \le Ki + k < K(i + 1)$. We show by induction on $t$ that an
exploration tree $T$ obtained by $t$ expansions has exactly $t$ expanded nodes and that every node of $T$ other than the
root $(0, 0)$ has its parent in $T$. For $t = 0$, $T = \{(0, 0)\}$ has no node other than the root, and the root is not
expanded, as its children have depth $1$. Let $T$ be obtained by $t$ expansions and satisfy both claims, and let $T'$ be
obtained from $T$ by expanding a leaf $(h, i)$, which adds its children $(h + 1, Ki + k)$, $0 \le k \le K - 1$. Every
node of $T'$ other than the root has its parent in $T'$: a node of $T$ has its parent in $T \subseteq T'$, and an added
node has the parent $(h, i) \in T$. In $T'$, the node $(h, i)$ is expanded, as $K \ge 1$ gives it the child
$(h + 1, Ki)$, and every expanded node of $T$ stays expanded, as $T \subseteq T'$. A leaf $(g, j) \ne (h, i)$ of $T$
stays a leaf of $T'$, as an added node is a child of $(h, i)$ only. An added node $(h + 1, Ki + k)$ is a leaf of $T'$:
its children have depth $h + 2$, so they are not added nodes, and none of them is in $T$, since its parent
$(h + 1, Ki + k)$ would then be in $T$, and $(h, i)$, a leaf of $T$, has no child in $T$. So the expanded nodes of $T'$
are those of $T$ and $(h, i)$, which is not one of them, and their number is $t + 1$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.2, Remark 1, where the $n$ rounds of DOO give $n$
  expanded nodes ("This bound is in terms of the number of expanded nodes $n$"); the count is immediate from the
  construction of Section 3.1, each expansion turning a leaf into an expanded node.

## Depends on

- [Exploration trees](exploration-trees.md)
- [Expanded nodes of an exploration tree](expanded-nodes.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Cardinality after inserting a new element](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-insert-of-not-mem.md)
