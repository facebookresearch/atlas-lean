# Consistency of the Poisson construction across sample sizes

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$, and let $\Pi^1, \Pi^2, \dots$ be the [Poisson constructions](poisson-construction-on-a-finite-sample.md) on $\{1\}, \{1, 2\}, \dots$ built from one Poisson random measure $N$. Almost surely, for every $n \ge 1$ and $t \ge 0$, the restriction of $\Pi^{n+1}_t$ to $\{1, \dots, n\}$, whose blocks are the nonempty traces $B \cap \{1, \dots, n\}$ of its blocks $B$ (the [pull-back](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md) along the inclusion of $\{1, \dots, n\}$ into $\{1, \dots, n + 1\}$), is $\Pi^n_t$.

Consequently, almost surely there is exactly one process $(\Pi_t)_{t \ge 0}$ with values in the partitions of the positive integers whose restriction to $\{1, \dots, n\}$ is $\Pi^n_t$ for every $n \ge 1$ and $t \ge 0$: two integers $i$ and $j$ lie in the same block of $\Pi_t$ exactly when they lie in the same block of $\Pi^n_t$ for $n = \max(i, j)$.

## Depends on

- [Poisson construction of the Λ-coalescent on a finite sample](poisson-construction-on-a-finite-sample.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of this consistency from the [Poisson construction on a finite sample](poisson-construction-on-a-finite-sample.md) needs. The read source states the consistency, and the resulting process on the partitions of the positive integers, without a proof (the paragraph after Theorem 3.2, p. 70).

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3, the paragraph after Theorem 3.2: the restrictions are consistent and so define a unique process $\Pi$ on the partitions of the positive integers whose restriction to $\{1, \dots, n\}$ is $\Pi^n$ (p. 70).
