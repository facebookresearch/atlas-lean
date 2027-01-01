# Progressions from divergent reciprocals under a summable dyadic extremal bound

Let $k\ge2$, and for $N\in\mathbb N$ let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no arithmetic progression $a,a+d,\ldots,a+(k-1)d$ with $d>0$, as in [Largest size of a progression-free subset of $\{1, \dots, N\}$](arithmetic-progressions-and-progression-free-set/max-card.md). Suppose that the series $\sum_{m\ge0}r_k(2^m)/2^m$, whose terms are nonnegative, converges. Let $A\subseteq\mathbb N$ and let $u_n$ be $1/n$ for positive $n\in A$ and zero otherwise (in particular $u_0=0$, regardless of whether $0\in A$). If $\sum_n u_n$ is not summable, then there exist $a,d\in\mathbb N$ with $d>0$ and $a+id\in A$ for all $0\le i<k$.

## Depends on

- [Largest size of a progression-free subset of $\{1, \dots, N\}$](arithmetic-progressions-and-progression-free-set/max-card.md)

## Proof depends on

- [Progression-free subsets are bounded by the extremal size](arithmetic-progressions-and-progression-free-set/card-le-max-card.md)

## Proof outline

Suppose that $A$ contains no such progression. For each $m\ge0$, the elements of $A$ in the dyadic block $[2^m,2^{m+1})$, shifted down by $2^m-1$ into $\{1,\ldots,2^m\}$, still contain none, so by the extremal bound there are at most $r_k(2^m)$ of them. Each has reciprocal at most $2^{-m}$, so the block contributes at most $r_k(2^m)/2^m$ to $\sum_n u_n$. Summing over the blocks bounds every finite partial sum of $\sum_n u_n$ by $\sum_{m\ge0}r_k(2^m)/2^m$; as $u_n\ge0$, $\sum_n u_n$ is then summable.

## Expansion

Give the summation over dyadic blocks a page of its own, for any set $A$ of positive integers: every partial sum of its reciprocals is at most $\sum_{m\ge0}|A\cap[2^m,2^{m+1})|/2^m$. What is left is the extremal bound on each block.

## Sources

- J. M. Fraser, [*Almost arithmetic progressions in the primes and other large sets*](https://doi.org/10.1080/00029890.2019.1586264), The American Mathematical Monthly 126 (2019), no. 6, 553–558, read in [arXiv:1809.01409v2](https://arxiv.org/abs/1809.01409v2): the proof of Lemma 2.2, Section 3.2, for the summation over the blocks $[2^m,2^{m+1})$, which bounds a sum of reciprocals by the number of elements in each block.
- S. Peluse, *Recent progress on bounds for sets with no three terms in arithmetic progression*, Séminaire Bourbaki, volume 2021/2022, exposé 1196, Astérisque 438 (2022), Introduction, p. 548, for the same kind of reduction at every length $k$, by partial summation from an explicit bound for the largest progression-free subset of the first $N$ integers. The text is also [arXiv:2206.10037v2](https://arxiv.org/abs/2206.10037v2).
- These texts do not state the hypothesis as a convergent dyadic series; the statement in this form is derived here from the steps they are cited for.
- OpenAI math repository.
