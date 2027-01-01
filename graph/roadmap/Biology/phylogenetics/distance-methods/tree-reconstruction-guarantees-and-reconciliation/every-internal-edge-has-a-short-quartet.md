# Every internal edge of a binary tree has a short quartet around it

Let $T$ be an unrooted binary tree with $n\ge4$ labelled leaves, and let $e=\{u,v\}$ be an internal edge. The vertex $u$ has two neighbors $u_1,u_2$ other than $v$, and $v$ has two neighbors $v_1,v_2$ other than $u$. For each $w$ of these four vertices delete the edge that joins $w$ to its endpoint of $e$, and choose a leaf of $T$ that is nearest to $w$ in the part that contains $w$. If $w$ is a leaf, choose $w$.

1. The four chosen leaves form a [short quartet](depth-and-short-quartets-of-a-binary-tree.md), and $e$ is the internal edge that belongs to it.
2. Any two leaves of a short quartet of $T$ are joined by a path of at most $2\operatorname{depth}(T)+3$ edges.

## Depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

- [Unique paths in a tree](../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the smallest subtree that contains the four leaves

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Section 2 (not read; unverified): background, for short quartets.
- The statement in this form and its proof are derived here.
