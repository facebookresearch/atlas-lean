# Exact cherry distribution of unrooted PDA trees

Let $B_n$ be the number of cherries (pairs of leaves adjacent to a common vertex) and $A_n$ the number of pitchforks (subtrees with exactly three leaves) of a random unrooted binary phylogenetic tree with $n$ leaves. Under the **PDA model** the tree is uniform over all $(2n-5)!!$ unrooted trees. The Yule–Harding–Kingman model, in which the tree is grown by attaching each new leaf to a uniformly chosen pendant edge, has [its own page](cherry-distribution-of-unrooted-yhk-trees.md).

**Theorem (PDA).** For $n\ge4$ and $1<k<n$,

$$\mathbb{P}(B_{n+1}=k)=\frac{n+2k-3}{2n-3}\,\mathbb{P}(B_n=k)+\frac{n-2k+2}{2n-3}\,\mathbb{P}(B_n=k-1),$$

and the [closed form](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/uniform-prob-cherry-count-eq.md), the
[mean](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/cherry-mean-eq.md) and the [variance](../../tree-shape-and-balance/cherries-and-pitchforks-in-random-trees/cherry-distribution/cherry-variance-eq.md) of $B_n$ have
pages of their own. For the pitchforks, $\mathbb{E}_{\mathrm{PDA}}(A_n)=\dfrac{n(n-1)(n-2)}{2(2n-5)(2n-7)}$ for $n\ge6$.

**Theorem (log-concavity).** For $n\ge4$ and $2\le k\le n/2$ the unrooted PDA cherry probability mass function $\sigma_n(k)=\mathbb{P}_{\mathrm{PDA}}(B_n=k)$ is strictly log-concave: $\sigma_n(k)^2>\sigma_n(k-1)\sigma_n(k+1)$. For $n>8$, with $\nabla(n)=\lceil n/4\rceil$, $\sigma_n(k-1)<\sigma_n(k)$ for $2\le k\le\nabla(n)$ and $\sigma_n(k)>\sigma_n(k+1)$ for $\nabla(n)\le k\le n/2$, so $\nabla(n)$ is the unique mode (Theorem 7; the source prints the first range as $2\le k<\nabla(n)$, but its ratio $\sigma_n(t-1)/\sigma_n(t)$ is increasing and equals $1$ only at the non-integer $t=(n+1)(n+2)/(2(2n-1))$, whose integer part is $\nabla(n)$).

## Expansion

An unrooted tree on $n+1$ leaves arises from one on $n$ leaves by subdividing one of its $2n-3$ edges and attaching the new leaf. Attaching to a pendant edge of a cherry leaf keeps the cherry count; attaching to a pendant edge of a non-cherry leaf creates a cherry; attaching to an interior edge keeps it. Counting edges of each kind ($2k$ cherry pendant edges, $n-2k$ other pendant edges, $n-3$ interior edges) gives the PDA recursion, where all $2n-3$ edges are equally likely. The closed form solves that recursion, and log-concavity follows from it by induction; the joint recursions for $(A_n,B_n)$ give the pitchfork moments.

## Sources

- K. P. Choi, A. Thompson, T. Wu, "On cherry and pitchfork distributions of random rooted and unrooted phylogenetic trees", *Theoretical Population Biology* 132 (2020), pp. 1–15, <https://doi.org/10.1016/j.tpb.2020.02.001>; read in arXiv:2002.12643v1, whose numbering is used here, <https://doi.org/10.48550/arXiv.2002.12643>: Theorems 1, 3 and 7, Corollary 1 and Proposition 2.
