# Every multivariate proper hypergeometric term has a k-free recurrence

Every proper hypergeometric term $F(n, \mathbf{k})$ in $r$ summation variables satisfies a nontrivial $k$-free recurrence: there are orders $\mathbf{I}, J$ and polynomials $\alpha(\mathbf{i}, j, n)$ in $n$, not all zero, with

$$
\sum_{j=0}^{J} \sum_{0 \le \mathbf{i} \le \mathbf{I}} \alpha(\mathbf{i}, j, n)\, F(n - j, \mathbf{k} - \mathbf{i}) = 0
$$

at every point $(n_0, \mathbf{k}_0) \in \mathbb{Z}^{r+1}$ where $F(n_0, \mathbf{k}_0) \ne 0$ and every value $F(n_0 - j, \mathbf{k}_0 - \mathbf{i})$ occurring in it is well defined. Moreover one may take $J = \lfloor \beta^{r} / r! \rfloor$, where $\beta = \sum_{s=1}^{p} \sum_{t=1}^{r} |(\mathbf{b}_s)_t| + \sum_{s=1}^{q} \sum_{t=1}^{r} |(\mathbf{v}_s)_t|$.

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

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the form, the polyhedra and the degree parameters.
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/sister-celine-k-free-recurrence-existence.md), the one-variable case.

## Proof depends on

The proof is not broken down here.

## Expansion

Record the counting argument of §4.1, pp. 26-27, as its own pages: that each term of the recurrence, over the common denominator, contributes a numerator polynomial in $\mathbf{k}$ of degree at most $\beta I + \gamma J + \deg P$; that a polynomial of that degree in $r$ variables has $C(r + \beta I + \gamma J + \deg P, r)$ monomials, every one of whose coefficients must vanish; that the number of available coefficients $\alpha(\mathbf{i}, j, n)$ is $(J+1)(I+1)^r$; and that $(J+1)(I+1)^r$ exceeds the number of conditions for all large $I$ once $J > \beta^r / r! - 1$, which is where the stated order comes from.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>: Theorem 4.1, §4.1, p. 27, with the order bound (4.1.6) and the counting argument on pp. 26-27. (Read in the authors' preprint of the paper, as posted by the second author; the published text was not checked.)
