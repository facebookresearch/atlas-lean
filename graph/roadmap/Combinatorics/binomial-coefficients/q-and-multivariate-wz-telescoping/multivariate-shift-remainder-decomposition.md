# Telescoping certificates from the shift-operator remainder

Let $F(n, \mathbf{k})$ be a proper hypergeometric term in $r$ summation variables. Then there are a positive integer $J$, polynomials $a_0(n), \dots, a_J(n)$ in $n$, not all zero, and functions $G_1, \dots, G_r$, each of the form $G_i(n, \mathbf{k}) = R_i(n, \mathbf{k}) F(n, \mathbf{k})$ with $R_i$ rational, such that

$$
a_0(n) F(n, \mathbf{k}) + \dots + a_J(n) F(n - J, \mathbf{k}) = \sum_{i=1}^{r} \Delta_i G_i(n, \mathbf{k})
$$

at every $(n, \mathbf{k})$ where $F \ne 0$ and every value appearing in its $k$-free recurrence is well defined. Here $\Delta_i$ is the forward difference in the $i$th summation variable, $\Delta_i G(n, \mathbf{k}) = G(n, k_1, \dots, k_i + 1, \dots, k_r) - G(n, \mathbf{k})$.

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$ with $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$ of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k})\, \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right)\, \prod_{i=1}^{r} \xi_i^{k_i},
$$

where $P$ is a polynomial, the $a_s, u_s$ and the entries of the integer vectors $\mathbf{b}_s, \mathbf{v}_s$ are integers, the $c_s, w_s$ are constants and the $\xi_i$ are nonzero constants. A **$k$-free recurrence** for $F$ is a relation

$$
\sum_{j=0}^{J} \sum_{0 \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero.

Write $N$ for the backward shift in $n$, $N f(n) = f(n-1)$, and $K_i$ for the backward shift in $k_i$. A $k$-free recurrence is then an identity $H(N, n, K_1, \dots, K_r) F(n, \mathbf{k}) = 0$ with $H$ polynomial in its arguments and free of $\mathbf{k}$.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the form of $F$ and of the recurrence.
- [Creative telescoping pair (Z-pair)](../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md), the one-variable certificate.

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md), which supplies the operator $H$.

## Expansion

The remaining step is the Taylor expansion of $H$ about $\mathbf{K} = \mathbf{1}$: write $H(N, n, \mathbf{K}) = H(N, n, \mathbf{1}) + \sum_{i=1}^{r} (K_i - 1) V_i(N, n, \mathbf{K})$ with the $V_i$ polynomial, apply both sides to $F$, and read off $G_i = V_i(N, n, \mathbf{K}) F$, each a rational multiple of $F$ because every $F(n-j, \mathbf{k} - \mathbf{i})$ is. Record as its own page the degenerate case $H(N, n, \mathbf{1}) = 0$, in which the left-hand side is trivial and a recurrence of smaller order has to be used instead.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>: Theorem 4.2A, §4.2, p. 28, with the expansion of $H$ about $\mathbf{K} = \mathbf{1}$ on the same page. (Read in the authors' preprint of the paper, as posted by the second author; the published text was not checked.)
