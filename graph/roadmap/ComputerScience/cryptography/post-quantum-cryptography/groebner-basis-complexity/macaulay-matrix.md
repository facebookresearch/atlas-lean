# Macaulay matrix of a polynomial system

For a finite polynomial system $F = (f_1, \dots, f_m)$ over a field $k$, a monomial order $\prec$, and an integer degree bound $d \ge 0$, the degree-$d$ Macaulay matrix $\mathcal{M}_d(F)$ tabulates the coefficients of all monomial multiples $t \cdot f_i$ of degree at most $d$.

Let $k$ be a field, $n \ge 1$, $\prec$ a monomial order on $k[x_1, \dots, x_n]$, and $F = (f_1, \dots, f_m)$ a finite tuple of nonzero polynomials in $k[x_1, \dots, x_n]$ with total degrees $d_i = \deg(f_i) \ge 1$.

1. **Affine Macaulay matrix:** For an integer $d \ge \min_i d_i$, let $T_{\le d}$ be the list of all monomials in $x_1, \dots, x_n$ of total degree at most $d$, ordered strictly decreasing with respect to $\prec$, so $|T_{\le d}| = \binom{n + d}{d}$. The *affine Macaulay matrix* $\mathcal{M}_{\le d}(F)$ over $k$ has one column for each $u \in T_{\le d}$ and one row for each pair $(t, i)$ with $1 \le i \le m$ and $t$ a monomial satisfying $\deg(t) + d_i \le d$, whose entry in column $u$ is the coefficient of $u$ in $t \cdot f_i$.
2. **Homogeneous Macaulay matrix:** When every $f_i$ is homogeneous of degree $d_i$, the *homogeneous degree-$d$ Macaulay matrix* $\mathcal{M}_d(F)$ restricts columns to monomials of exact degree $d$ (of cardinality $\binom{n + d - 1}{d}$) and rows to pairs $(t, i)$ with $\deg(t) = d - d_i$ (for those $i$ with $d_i \le d$).

By construction, the row space of $\mathcal{M}_{\le d}(F)$ (respectively $\mathcal{M}_d(F)$) is isomorphic to the $k$-vector space of polynomial combinations $\sum_{i=1}^m g_i f_i$ with $\deg(g_i) + d_i \le d$ (respectively homogeneous combinations of exact degree $d$).

## Depends on

- [Monomial order](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md)

## Proof depends on

None.

## Sources

- D. Lazard, "Gröbner bases, Gaussian elimination and resolution of systems of algebraic equations", *EUROCAL 1983*, LNCS 162, Springer, 1983, Section 2 ([DOI 10.1007/3-540-12868-9_99](https://doi.org/10.1007/3-540-12868-9_99)).
- M. Bardet, J.-C. Faugère, and B. Salvy, "On the complexity of the $F_5$ Gröbner basis algorithm", *Journal of Symbolic Computation* 70, 2015, Section 2 ([DOI 10.1016/j.jsc.2014.09.025](https://doi.org/10.1016/j.jsc.2014.09.025)).
