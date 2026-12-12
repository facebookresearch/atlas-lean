# Erdős's conjecture on arithmetic progressions from divergent reciprocals

This page states a conjecture of Erdős. It does not claim that the conjecture is proved.

**Conjecture.** Let $A\subseteq\mathbb N$ and let $u_n$ be $1/n$ for positive $n\in A$ and zero otherwise (in particular $u_0=0$, regardless of whether $0\in A$). If $\sum_n u_n$ is not summable, then for each natural $k$ there exist $a,d\in\mathbb N$ with $d>0$ and $a+id\in A$ for all $0\le i<k$. For $k=0$ the membership condition is vacuous.

**Status (as of the sources below).** For $k\le2$ the statement is immediate, because a set whose reciprocals have a divergent sum has at least two elements. For $k=3$ it is a theorem of Bloom and Sisask (2020). For $k\ge4$ the sources below leave it open; this page does not certify its present status. For a given $k\ge2$ it would follow from the convergence of one series: see [the reduction to a summable dyadic extremal bound](progressions-from-divergent-reciprocals-under-a-dyadic-bound.md).

## Depends on

- Restricted reciprocal series with zero convention and natural arithmetic progressions of positive step.

## Expansion

For a given length $k\ge2$, [the reduction](progressions-from-divergent-reciprocals-under-a-dyadic-bound.md) leaves one finite quantitative input: convergence of the series $\sum_{m\ge0}r_k(2^m)/2^m$, where $r_k(N)$ is the largest size of a subset of $\{1,\ldots,N\}$ with no length-$k$ arithmetic progression of positive common difference. For $k=3$ this input is known, and that case can have a page of its own: start from [Kelley–Meka: Roth numbers are below every power of the logarithm](roth-numbers-and-three-term-progressions/bounds-for-roth-numbers/roth-number-log-power-decay-holds.md), whose $r_3(N)$ is the largest size of a progression-free subset of $\{0,\ldots,N-1\}$ instead. For $k\ge4$, record the input as a page only once a published source settles it. Treat lengths 0 and 1 separately; do not replace divergent reciprocals by positive upper density.

## Sources

- J. L. Gerver, [*The sum of the reciprocals of a set of integers with no arithmetic progression of $k$ terms*](https://www.ams.org/journals/proc/1977-062-02/S0002-9939-1977-0439796-9/S0002-9939-1977-0439796-9.pdf), Proceedings of the American Mathematical Society 62 (1977), 211–214, p. 211, where the statement for a given $k\ge3$ is recorded as a conjecture of Erdős, in the equivalent form that the reciprocals of a set of positive integers with no $k$-term progression have a convergent sum.
- S. Peluse, *Recent progress on bounds for sets with no three terms in arithmetic progression*, Séminaire Bourbaki, volume 2021/2022, exposé 1196, Astérisque 438 (2022), Introduction: the conjecture for all lengths and the bound on progression-free sets that would prove it, p. 548; the case of length 3, Theorem 0.2 and the sentence after it, p. 549. The text is also [arXiv:2206.10037v2](https://arxiv.org/abs/2206.10037v2).
- T. F. Bloom and O. Sisask, *Breaking the logarithmic barrier in Roth's theorem on arithmetic progressions*, [arXiv:2007.03528v2](https://arxiv.org/abs/2007.03528v2), a preprint, Corollary 1.2, for $k=3$. The refereed bound in T. F. Bloom and O. Sisask, [*The Kelley–Meka bounds for sets free of three-term arithmetic progressions*](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-p.pdf), Essential Number Theory 2 (2023), Theorem 1, p. 16, gives this case again through the reduction.
- A. Walker, *Integer sets of large harmonic sum which avoid long arithmetic progressions*, [arXiv:2203.06045v2](https://arxiv.org/abs/2203.06045v2) (4 September 2025), a preprint, introduction, for the status: the suprema of the reciprocal sums over the sets without a $k$-term progression, which are finite for every $k$ exactly when the conjecture holds, are known to be finite for $k=3$ and not for larger $k$.
- OpenAI math repository.
