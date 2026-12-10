# Almost all binary trees contain a snowflake

This page asks how likely it is that a binary phylogenetic tree contains a snowflake. The tree is drawn uniformly at random from all such trees on $n$ labelled leaves, and the question is what happens as $n$ grows.

Let $\mathcal B(n)$ be the set of unrooted binary phylogenetic trees on the leaf set $[n]=\{1,\dots,n\}$. These are unrooted trees whose leaves are labelled by $[n]$ and whose unlabelled interior vertices have degree $3$. So $B(n)=|\mathcal B(n)|=(2n-5)!!=\frac{(2n-4)!}{(n-2)!\,2^{n-2}}$, where $m!!$ is the product of the odd numbers from $1$ to $m$.

A **snowflake** in $T\in\mathcal B(n)$ is a subtree consisting of a distinguished interior vertex $v$ (its centre) together with six interior vertices at distance $2$ from $v$. Equivalently, $v$ is the centre of a snowflake if and only if every leaf of $T$ is at distance at least $3$ from $v$.

Let $X_n$ be the number of snowflake centres in a tree drawn uniformly from $\mathcal B(n)$. This is the number of interior vertices of the tree that are the centre of at least one snowflake. So $\mathbb P(X_n=0)$ is the fraction of trees in $\mathcal B(n)$ that contain no snowflake.

**Theorem.** $\mathbb P(X_n=0)\to 0$ as $n\to\infty$: the fraction of binary phylogenetic trees on $n$ leaves that contain a snowflake tends to $1$.

## Depends on

None.

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Mean number of snowflake centres](mean-number-of-snowflake-centres.md)
- [Number of forests of rooted binary trees](number-of-forests-of-rooted-binary-trees.md)

## Expansion

For the theorem one shows $\mathbb E(X_n^2)\sim n^2 2^{-14}$. Pairs of centres at distance at most $4$ contribute $O(n)$, and the remaining pairs factor through a forest count. So $\operatorname{Var}(X_n)=o(n^2)$, and with $\mathbb E(X_n)\sim n\,2^{-7}$, Chebyshev's inequality concludes.

Snowflakes matter because the binary trees containing one are exactly those trees $T$ for which the smallest set of characters that are homoplasy-free only on $T$ has the maximum possible size $N(T)=4$ (Huber et al. 2023). So almost every large binary tree needs four such characters.

## Sources

- F. Bienvenu and M. Steel, "0–1 laws for pattern occurrences in phylogenetic trees and networks", Bulletin of Mathematical Biology 86(8) (2024) 94, <https://doi.org/10.1007/s11538-024-01316-x>, PMCID PMC11561131. Theorem 4 (Section 2).
