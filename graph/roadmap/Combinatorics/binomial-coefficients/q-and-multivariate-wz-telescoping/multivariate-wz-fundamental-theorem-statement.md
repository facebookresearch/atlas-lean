# Wilf-Zeilberger fundamental theorem for multivariate hypergeometric sums

Every proper hypergeometric term $F(n, \mathbf{k})$ in $r$ summation variables satisfies a nontrivial $k$-free recurrence with rational telescoping certificates: there are polynomials $a_0(n), \dots, a_J(n)$ in $n$, not all zero, and rational functions $R_1, \dots, R_r$ such that, with $G_i = R_i F$,

$$
a_0(n) F(n, \mathbf{k}) + \dots + a_J(n) F(n - J, \mathbf{k}) = \sum_{i=1}^{r} \Delta_i G_i(n, \mathbf{k}),
$$

where $\Delta_i G(n, \mathbf{k}) = G(n, k_1, \dots, k_i + 1, \dots, k_r) - G(n, \mathbf{k})$. When the term is admissible, so that each $F(n, \cdot)$ has compact support surrounded by a zone of zeros, summing over $\mathbf{k}$ leaves a nontrivial recurrence with polynomial coefficients for the multisums $S(n) = \sum_{\mathbf{k}} F(n, \mathbf{k})$, so those multisums are P-recursive.

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$ with $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$ of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k})\, \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right)\, \prod_{i=1}^{r} \xi_i^{k_i},
$$

where $P$ is a polynomial, the $a_s, u_s$ and the entries of the integer vectors $\mathbf{b}_s, \mathbf{v}_s$ are integers, the $c_s, w_s$ are constants and the $\xi_i$ are nonzero constants. A **$k$-free recurrence** for $F$ is a relation

$$
\sum_{j=0}^{J} \sum_{0 \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md)
- [Proper hypergeometric term](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)
- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md)
- [Telescoping certificates from the shift-operator remainder](multivariate-shift-remainder-decomposition.md)
- [From a telescoped certificate to a recurrence for the multisum](multivariate-finite-support-telescoping.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>: Theorem 4.1 (§4.1, p. 27), Theorem 4.2A (§4.2, p. 28) and Theorem 4.2B with the admissibility conditions (§4.2, p. 29). (Read in the authors' preprint of the paper, as posted by the second author; the published text was not checked.)
- M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 4, <https://www2.math.upenn.edu/~wilf/AeqB.html>, the textbook account. (Not consulted for this page.)
