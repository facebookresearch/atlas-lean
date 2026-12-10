# Mean number of snowflake centres

This page computes the expected number of snowflake centres in a binary phylogenetic tree. The tree is drawn uniformly at random from all such trees on $n$ labelled leaves, and the page gives the exact value and its growth as $n$ becomes large.

Let $\mathcal B(n)$ be the set of unrooted binary phylogenetic trees on the leaf set $[n]=\{1,\dots,n\}$. These are unrooted trees whose leaves are labelled by $[n]$ and whose unlabelled interior vertices have degree $3$. So $B(n)=|\mathcal B(n)|=(2n-5)!!=\frac{(2n-4)!}{(n-2)!\,2^{n-2}}$, where $m!!$ is the product of the odd numbers from $1$ to $m$.

A **snowflake** in $T\in\mathcal B(n)$ is a subtree consisting of a distinguished interior vertex $v$ (its centre) together with six interior vertices at distance $2$ from $v$. Equivalently, $v$ is the centre of a snowflake if and only if every leaf of $T$ is at distance at least $3$ from $v$.

Let $X_n$ be the number of snowflake centres in a tree drawn uniformly from $\mathcal B(n)$. This is the number of interior vertices of the tree that are the centre of at least one snowflake. $\mathbb E$ denotes expectation, and $a_n\sim b_n$ means $a_n/b_n\to 1$ as $n\to\infty$.

**Theorem.** For $n\ge 12$,

$$\mathbb E(X_n)=4\cdot\frac{(2n-13)!}{(2n-4)!}\cdot\frac{(n-2)!}{(n-12)!}\sim n\,2^{-7}.$$

## Depends on

None.

## Proof depends on

- [Number of forests of rooted binary trees](number-of-forests-of-rooted-binary-trees.md)

## Expansion

Take a pair $(T,v)$ with $T\in\mathcal B(n)$ and $v$ a snowflake centre of $T$. Such a pair is a choice of $12$ pendant rooted subtrees, which form a forest counted by $N(n,12)$, the number of forests of $12$ rooted binary phylogenetic trees whose leaf sets partition $[n]$. These subtrees are arranged around the snowflake skeleton in $12!/(2^9\cdot 3!)$ ways. Writing $S(n)$ for the set of such pairs, this gives $\mathbb E(X_n)=|S(n)|/B(n)$. The first moment alone only gives $\liminf\mathbb P(X_n>0)\ge 2^{-7}$.

## Sources

- F. Bienvenu and M. Steel, "0–1 laws for pattern occurrences in phylogenetic trees and networks", Bulletin of Mathematical Biology 86(8) (2024) 94, <https://doi.org/10.1007/s11538-024-01316-x>, PMCID PMC11561131. Lemma 2 and Corollary 3 (Section 2).
