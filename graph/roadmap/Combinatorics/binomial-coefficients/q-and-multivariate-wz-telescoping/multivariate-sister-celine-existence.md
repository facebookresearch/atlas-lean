# Every multivariate proper hypergeometric term has a k-free recurrence

Every proper hypergeometric term $F(n, \mathbf{k})$ in $r$ summation variables satisfies a nontrivial $k$-free recurrence: there are orders $\mathbf{I}, J$ and polynomials $\alpha(\mathbf{i}, j, n)$ in $n$, not all zero, such that the recurrence holds at every point $(n_0, \mathbf{k}_0) \in \mathbb{Z}^{r+1}$ for which $F(n_0, \mathbf{k}_0) \ne 0$ and every value $F(n_0 - j, \mathbf{k}_0 - \mathbf{i})$ occurring in it is well defined. One may take $J = J^{*} = \left\lfloor \beta^{r} / r! \right\rfloor$, where

$$
\beta = \sum_{s=1}^{p} \sum_{t=1}^{r} |(\mathbf{b}_s)_t| + \sum_{s=1}^{q} \sum_{t=1}^{r} |(\mathbf{v}_s)_t| .
$$

A single term of the recurrence, put over the common denominator, contributes to the numerator a polynomial in $\mathbf{k}$ of degree at most $\beta I + \gamma J + \deg P$, where

$$
\gamma = \sum_{s=1}^{p} a_s^{+} + \left( - \sum_{s=1}^{p} a_s \right)^{+} + \left( \sum_{s=1}^{q} u_s \right)^{+} + \sum_{s=1}^{q} (-u_s)^{+}, \qquad x^{+} = \max(x, 0).
$$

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

- [Proper hypergeometric terms in several summation variables](multivariate-proper-hypergeometric-term.md), for the form and the recurrence.

## Proof depends on

The proof is not broken down here.

## Expansion

Record the counting argument as its own pages: the degree bound above, obtained from the numerator and denominator degrees of a single term; that a polynomial of degree $\beta I + \gamma J + \deg P$ in $r$ variables has $C(r + \beta I + \gamma J + \deg P,\, r)$ monomials, every coefficient of which must vanish; that the available coefficients $\alpha(\mathbf{i}, j, n)$ number $(J+1)(I+1)^r$; and that $(J+1)(I+1)^r$ exceeds the number of conditions for all large $I$ once $J > \beta^r / r! - 1$, which gives the stated order.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities", *Invent. Math.* 108 (1992), 575-633, <https://doi.org/10.1007/BF02100618>, read in the published text: Theorem 4.1 and the bound (4.1.6), §4.1, p. 608, with the degree bound and the counting on pp. 607-608.
