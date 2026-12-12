# Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums

Every multivariate proper hypergeometric term $F(n, k_1, \dots, k_d)$ satisfies a nontrivial $k$-free recurrence with rational multi-index telescoping certificates $L(n, S_n) F = \sum_{r=1}^d \Delta_{k_r}(R_r F)$, proving that compactly supported multisums are P-recursive.

Let $K$ be a field of characteristic $0$ and let $d \ge 1$. A function $F(n, \mathbf{k})$ on $\mathbb{N} \times \mathbb{Z}^d$ (with $\mathbf{k} = (k_1, \dots, k_d)$) is a **multivariate proper hypergeometric term** if it is a polynomial in $(n, k_1, \dots, k_d)$ times a finite ratio of factorials of integer-linear forms in $(n, k_1, \dots, k_d)$ times $\prod_{r=1}^{d} \xi_r^{k_r}$ ($\xi_r \in K^\times$).

**Fundamental Theorem (Wilf–Zeilberger 1992):** For every multivariate proper hypergeometric term $F(n, \mathbf{k})$ over $K$, there exist:

1. A nonzero linear difference operator $L(n, S_n) = \sum_{j=0}^{J} a_j(n)\, S_n^j$ with $a_j \in K[n]$ independent of $k_1, \dots, k_d$;
2. Rational functions $R_1, \dots, R_d \in K(n, k_1, \dots, k_d)$ defining hypergeometric mates $G_r(n, \mathbf{k}) = R_r(n, \mathbf{k})\, F(n, \mathbf{k})$ (extended across removable singularities);

such that on the generic domain of $F$,

$$
L(n, S_n)\, F(n, \mathbf{k}) = \sum_{r=1}^{d} \Delta_{k_r} G_r(n, \mathbf{k}),
$$

where $\Delta_{k_r} G_r(n, \mathbf{k}) = G_r(n, k_1, \dots, k_r + 1, \dots, k_d) - G_r(n, \mathbf{k})$. When $F(n, \cdot)$ and every $G_r(n, \cdot)$ have finite support in $\mathbb{Z}^d$ for each $n \ge 0$, summing over $\mathbf{k} \in \mathbb{Z}^d$ yields the certified homogeneous recurrence $L(n, S_n) S(n) = 0$ for $S(n) = \sum_{\mathbf{k} \in \mathbb{Z}^d} F(n, \mathbf{k})$.

## Expansion

This umbrella theorem should be expanded into four intermediate steps following Wilf–Zeilberger (1992), Section 4:

1. Define multivariate proper hypergeometric terms and their slope complexity parameters $(A, B)$ in $d$ summation variables.
2. Prove the multivariate Sister Celine existence lemma: by counting monomials of bounded degree in $K(n)[k_1, \dots, k_d]$ versus shifts in $(S_n, S_{k_1}, \dots, S_{k_d})$, construct a nontrivial $\mathbf{k}$-free operator $P(n, S_n, S_{k_1}, \dots, S_{k_d})$ annihilating $F(n, \mathbf{k})$.
3. Establish the shift-ideal remainder decomposition $P(n, S_n, \mathbf{S}_k) = P(n, S_n, \mathbf{1}) + \sum_{r=1}^{d} (S_{k_r} - 1) Q_r(n, S_n, \mathbf{S}_k)$ and resolve the degenerate case $P(n, S_n, \mathbf{1}) = 0$ via minimal-order shift reduction and holonomic dimension bounds.
4. Prove the multivariate finite-support telescoping corollary deducing $L(n, S_n) S(n) = 0$ from $L F = \sum_{r=1}^{d} \Delta_{k_r} G_r$.

## Depends on

- [Proper hypergeometric term](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)
- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)

## Proof depends on

- [Proper hypergeometric term](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md)
- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (Theorem 4.1, §4), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 4 (§4.5), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
