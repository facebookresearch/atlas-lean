# Exact cherry distribution of unrooted PDA trees

Under the **PDA model**, each of the $(2n-5)!!$ [unrooted binary tree classes](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/tree-class.md)
on $n\ge 4$ labelled leaves has the same probability. Write $B_n$ for the
[number of cherries](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/cherry-count.md),
pairs of leaves with a common neighbour, and $\sigma_n(k)$ for the
[probability](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/uniform-prob.md)
that $B_n=k$.

The [PDA recursion](../../tree-shape-and-random-phylogenies/unrooted-cherry-distribution/uniform-prob-cherry-count-succ.md)
relates $\sigma_{n+1}(k)$ to $\sigma_n(k)$ and $\sigma_n(k-1)$ for $1<k<n$.
The distinction is where the new leaf attaches. Subdividing a pendant edge of a
leaf outside a cherry creates a cherry. On a cherry's pendant edge the new cherry
replaces the old one, and on an interior edge the cherries do not change.
PDA gives all $2n-3$ edges equal weight, whereas the
[Yule–Harding–Kingman model](cherry-distribution-of-unrooted-yhk-trees.md) uses only pendant edges.

For a fixed $n$, the [closed form](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/uniform-prob-cherry-count-eq.md)
gives the masses for $2\le k\le n/2$. The
[strict log-concavity result](../../tree-shape-and-random-phylogenies/unrooted-cherry-distribution/uniform-prob-cherry-count-strict-log-con.md)
compares each such mass with its neighbours. For $n>8$ the
[mode result](../../tree-shape-and-random-phylogenies/unrooted-cherry-distribution/uniform-prob-cherry-count-mode.md)
describes the increase for $2\le k\le\nabla(n)$ and the decrease for
$\nabla(n)\le k\le n/2$, comparing $k$ with $k-1$ on the way up and with
$k+1$ on the way down, where $\nabla(n)=\lceil n/4\rceil$
(Theorem 7; the source prints the first range as $2\le k<\nabla(n)$, but its ratio $\sigma_n(t-1)/\sigma_n(t)$ is increasing and equals $1$ only at the non-integer $t=(n+1)(n+2)/(2(2n-1))$, whose integer part is $\nabla(n)$).

The [mean](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/cherry-mean-eq.md)
and [variance](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/cherry-variance-eq.md)
summarise the distribution of $B_n$. A [pitchfork](../../tree-shape-and-random-phylogenies/unrooted-cherry-distribution/pitchfork-count.md)
consists of a cherry and a third leaf attached to the neighbouring vertex.
For $n\ge 6$ the [pitchfork mean](../../tree-shape-and-random-phylogenies/unrooted-cherry-distribution/pitchfork-mean-eq.md)
gives the expected number of these three-leaf subtrees under the same uniform law.

## Sources

- K. P. Choi, A. Thompson, T. Wu, "On cherry and pitchfork distributions of random rooted and unrooted phylogenetic trees", *Theoretical Population Biology* 132 (2020), pp. 1–15, <https://doi.org/10.1016/j.tpb.2020.02.001>; read in arXiv:2002.12643v1, whose numbering is used here, <https://doi.org/10.48550/arXiv.2002.12643>: Theorems 1, 3 and 7, Corollary 1 and Proposition 2.
