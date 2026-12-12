# Cherry distribution of unrooted YHK trees

Let $B_n$ be the number of cherries (pairs of leaves adjacent to a common vertex) and $A_n$ the
number of pitchforks (subtrees with exactly three leaves) of an unrooted binary phylogenetic
tree with $n$ leaves grown under the **Yule–Harding–Kingman model**: the tree on four leaves is
the one unrooted binary tree on four leaves, and a tree on $n+1$ leaves comes from one on $n$
leaves by attaching the new leaf to a uniformly chosen one of its $n$ pendant edges. The
uniform (PDA) model, in which the tree is uniform over all $(2n-5)!!$ unrooted trees, has
[its own page](exact-cherry-distribution-of-unrooted-pda-trees.md).

**Theorem (recursion).** $\mathbb{P}(B_4=2)=1$, and for $n\ge4$ and $1<k<n$,

$$\mathbb{P}(B_{n+1}=k)=\frac{2k}{n}\,\mathbb{P}(B_n=k)+\frac{n-2k+2}{n}\,\mathbb{P}(B_n=k-1).$$

**Theorem (moments).** $\mathbb{E}_{\mathrm{YHK}}(B_n)=\frac{n}{3}+\frac{4}{(n-1)(n-2)}$ for $n\ge4$,
$\operatorname{Var}_{\mathrm{YHK}}(B_n)=\frac{2n}{45}-\frac{4(n^2-3n+14)}{3(n-1)^2(n-2)^2}$ for $n\ge5$, and
$\mathbb{E}_{\mathrm{YHK}}(A_n)=\frac{n}{6}+\frac{4(2n-3)}{(n-1)(n-2)(n-3)}$ for $n\ge6$.

**Theorem (log-concavity and comparison).** For $n\ge4$ and $2\le k\le n/2$ the mass function
$\tau_n(k)=\mathbb{P}_{\mathrm{YHK}}(B_n=k)$ is strictly log-concave,
$\tau_n(k)^2>\tau_n(k-1)\tau_n(k+1)$. For $n\ge6$ the ratio $\tau_n(k)/\sigma_n(k)$ to the
[PDA mass function](exact-cherry-distribution-of-unrooted-pda-trees.md) $\sigma_n$ is strictly
increasing in $k$, so the YHK model puts more weight on trees with many cherries.

## Expansion

Attaching the new leaf to a pendant edge of a cherry leaf keeps the cherry count, and attaching
it to any other pendant edge creates a cherry; with $2k$ pendant edges of the first kind and
$n-2k$ of the second among the $n$ pendant edges, and only pendant edges available, this gives
the recursion. The moments follow from it by summation, the joint recursion for $(A_n,B_n)$
gives the pitchfork mean, and log-concavity follows by induction from the recursion. The
comparison with the PDA model follows from the two recursions, whose attachment weights differ
by the interior edges the uniform model also offers.

## Sources

- K. P. Choi, A. Thompson, T. Wu, "On cherry and pitchfork distributions of random rooted and unrooted phylogenetic trees", *Theoretical Population Biology* 132 (2020), pp. 1–15, <https://doi.org/10.1016/j.tpb.2020.02.001>; read in arXiv:2002.12643v1, whose numbering is used here, <https://doi.org/10.48550/arXiv.2002.12643>: Theorem 6 (the recursion and the base case $\mathbb{P}(B_4=2)=1$), Corollary 2 (the
  cherry moments), Proposition 4 (the pitchfork mean), Theorem 7 (log-concavity) and Theorem 8
  (the comparison with the PDA model).
