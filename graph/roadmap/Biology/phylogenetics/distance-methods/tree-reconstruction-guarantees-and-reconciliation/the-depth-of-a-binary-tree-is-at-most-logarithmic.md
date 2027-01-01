# The depth of a binary tree is at most logarithmic in the number of its leaves

1. Let $d\ge0$ be an integer and let $R$ be a finite rooted tree in which every vertex has either two children or none; the vertices without children are the leaves. If every leaf has a distance of at least $d$ from the root, then $R$ has at least $2^d$ leaves.
2. Let $T$ be an unrooted binary tree with $n\ge4$ labelled leaves. Then $2^{\operatorname{depth}(T)}+2\le n$ for its [depth](depth-and-short-quartets-of-a-binary-tree.md). In particular $\operatorname{depth}(T)<\log_2n$.
3. For an integer $k\ge1$ join the roots of two complete binary trees of height $k$ by an edge. This tree has $n=2^{k+1}$ leaves, and its depth is $k=\log_2n-1$.

The depth is an integer, so item 2 says that $\operatorname{depth}(T)\le\lfloor\log_2(n-2)\rfloor$. For $n=2^{k+1}$ this bound is $k$, so the trees of item 3 attain it. In the inequality $2^{\operatorname{depth}(T)}+2\le n$ itself they have equality only for $k=1$.

## Depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Section 2 (not read; unverified): background, for the depth.
- The statement in this form and its proof are derived here.
