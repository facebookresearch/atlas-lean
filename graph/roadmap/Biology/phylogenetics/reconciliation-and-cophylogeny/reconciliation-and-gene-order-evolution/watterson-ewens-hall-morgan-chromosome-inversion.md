# Watterson-Ewens-Hall-Morgan chromosome inversion problem

Modelling gene order evolution by uniformly random inversions of a circular chromosome, the breakpoint count gives a lower bound on the inversion distance, and its expectation after k inversions is computed exactly from a Markov chain on the distance between two genes.

Let a circular chromosome carry $n\ge4$ unsigned genes, so that it has $n$ gaps between consecutive genes. One random inversion chooses an unordered pair of distinct gaps uniformly among the $\binom n2$ pairs and reverses the arc between them. Let $\pi_k$ be the order after $k$ independent inversions starting from $1,2,\dots,n$; a breakpoint of $\pi_k$ is an unordered adjacency $\{i,i+1\}$ (indices modulo $n$) of the original order that is not an adjacency of $\pi_k$; let $b(\pi_k)$ be their number and $d_{\mathrm{inv}}$ the inversion distance. For two marked genes at circular distance $\delta\in\{1,\dots,\lfloor n/2\rfloor\}$ and $1\le s\le n-1$, let $N_\delta(s)=\#\{(i,j):1\le i\le\delta,\ 1\le j\le n-\delta,\ i+j=s+1\}$, and define the matrix $\Pi$ on $\{1,\dots,\lfloor n/2\rfloor\}$ by

$$
\Pi(\delta,\delta')=\binom n2^{-1}\Big[\Big(\tbinom{\delta}{2}+\tbinom{n-\delta}{2}\Big)\mathbf 1[\delta'=\delta]+\sum_{s:\ \min(s,n-s)=\delta'}N_\delta(s)\Big].
$$

**Theorem (Watterson–Ewens–Hall–Morgan, 1982).** Under the hypotheses above, $\Pi$ is the transition matrix of the circular distance between two marked genes under one random inversion; every inversion changes the set of adjacencies in at most two places, and

$$
d_{\mathrm{inv}}(\pi)\ \ge\ \Big\lceil\tfrac{b(\pi)}{2}\Big\rceil,\qquad \mathbb E\,b(\pi_k)=n\big(1-(\Pi^k)_{1,1}\big).
$$

Indeed, two gaps on the same side of the marked pair leave their distance unchanged, while a gap at position $i$ on the short side and $j$ on the long side move one marked gene to distance $\min(s,n-s)$ with $s=i+j-1$ from the other. Each of the $n$ original adjacencies is present after $k$ steps exactly when its two genes are again at distance $1$. On ranges of $k$ where $k\mapsto\mathbb E\,b(\pi_k)$ is increasing, equating it with the observed breakpoint count gives a method-of-moments estimate of the number of inversions; the stationary probability of adjacency is $2/(n-1)$.

## Depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Proof depends on

- [Unsigned breakpoints are at most twice the unsigned reversal distance](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/ub-le-two-mul-udist.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random inversion model on circular unsigned gene orders.
2. Markov chain of the circular distance between two marked genes and the exact expected breakpoint count.
3. Breakpoint lower bound and the method-of-moments estimator on its range of monotonicity.

## Sources

- [G. A. Watterson, W. J. Ewens, T. E. Hall and A. Morgan, *The chromosome inversion problem*, Journal of Theoretical Biology (1982)](https://doi.org/10.1016/0022-5193(82)90384-8)
