# B_n is almost never a minimizer of the variance

This page asks how often the maximally balanced tree $B_n$ has the smallest variance of the leaves' depths among bifurcating trees with $n$ leaves, as the number of leaves grows.

**Definitions.** Rooted trees here have no out-degree-1 nodes. A tree is **bifurcating** when every internal node has exactly two children. For a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), $S(T) = \sum_x\delta_T(x)$ the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

A bifurcating tree is **maximally balanced** ($B_n$) if at every internal node the descendant leaves split into two sets whose sizes differ by at most $1$. For each $n$ there is exactly one such tree with $n$ leaves. Below, $m$ is a positive integer and $n$ ranges over the integers in $[2, 2^m]$.

**Theorem.** As $m\to\infty$, the fraction of $n \in [2, 2^m]$ for which $V(B_n)$ is minimal among bifurcating trees with $n$ leaves tends to $0$.

## Expansion

The trees depth-equivalent to $B_n$ (trees with the same multiset of leaf depths) have leaves on at most two consecutive levels. They minimize the spread only while $n$ is close to a power of $2$. Far from powers of $2$, putting almost all leaves on one level and paying for a single very shallow leaf reduces the variance below that of the two-level configuration.

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Theorem 3, <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.
