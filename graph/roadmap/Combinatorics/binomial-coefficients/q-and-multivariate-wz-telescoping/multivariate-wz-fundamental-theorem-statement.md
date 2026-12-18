# Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums

Every proper hypergeometric term $F(n, \mathbf{k})$ in $r$ summation variables satisfies a nontrivial $k$-free recurrence, and carries a telescoping certificate: there are polynomials $a_0(n), \dots, a_J(n)$, not all zero, and rational functions $R_1, \dots, R_r$ such that, with $G_i = R_i F$,

$$
a_0(n) F(n, \mathbf{k}) + \dots + a_J(n) F(n - J, \mathbf{k}) = \sum_{i=1}^{r} \Delta_i G_i(n, \mathbf{k})
$$

at every $(n, \mathbf{k}) \in \mathbb{N}^{r+1}$ where $F \ne 0$ and $F$ is well defined at all of the arguments appearing in the $k$-free recurrence. When $F$ is admissible, the multisum $f(n) = \sum_{\mathbf{k} \in \mathcal{S}(n)} F(n, \mathbf{k})$ satisfies, for $n > n_0$, a nontrivial linear homogeneous recurrence of order $J$, the order of that $k$-free recurrence, with polynomial coefficients, so those multisums are P-recursive. The certificate identity and the recurrence for the sums are separate statements: the first is about the summand, the second follows from the $k$-free recurrence under the admissibility conditions.

A **proper hypergeometric term** in $r$ summation variables is a function of $(n, \mathbf{k})$, $\mathbf{k} = (k_1, \dots, k_r) \in \mathbb{Z}^r$, of the form

$$
F(n, \mathbf{k}) = P(n, \mathbf{k}) \left( \prod_{s=1}^{p} (a_s n + \mathbf{b}_s \cdot \mathbf{k} + c_s)! \right) \big/ \left( \prod_{s=1}^{q} (u_s n + \mathbf{v}_s \cdot \mathbf{k} + w_s)! \right) z^{\mathbf{k}},
$$

where $P$ is a polynomial, the $a_s$, $u_s$ and the entries of $\mathbf{b}_s, \mathbf{v}_s$ are integers containing no additional parameters, the $c_s, w_s$ are integers that may involve unspecified parameters, and $z^{\mathbf{k}} = z_1^{k_1} \cdots z_r^{k_r}$. A factorial of a negative integer is read through $1/(-m)! = 0$ for $m > 0$, which is how the term vanishes off its support. A **$k$-free recurrence** for $F$, of orders $(\mathbf{I}, J)$ with $\mathbf{I} = (I, \dots, I)$, is a relation

$$
\sum_{0 \le j \le J} \sum_{\mathbf{0} \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n) F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

whose coefficients $\alpha(\mathbf{i}, j, n)$ are polynomials in $n$ alone, free of $\mathbf{k}$, and not all zero; an inequality between bold quantities holds componentwise.

## Depends on

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), which also carries the support polyhedra and admissibility.

## Proof depends on

- [Every multivariate proper hypergeometric term has a k-free recurrence](multivariate-sister-celine-existence.md)
- [Telescoping certificates from the shift-operator remainder](multivariate-shift-remainder-decomposition.md)
- [A recurrence for the multisum of an admissible term](multivariate-multisum-recurrence.md)

## Remarks

The one-variable theory stands beside this one: the proper hypergeometric term, Sister Celine's $k$-free recurrence and the creative telescoping pair in a single summation variable are the $r = 1$ case, treated in §3 of the same paper.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>, read in the published text: Theorem 4.1 (§4.1, p. 608), Theorem 4.2A (§4.2, p. 609), Theorem 4.2B and Theorem 4.2C (§4.2, p. 610).
