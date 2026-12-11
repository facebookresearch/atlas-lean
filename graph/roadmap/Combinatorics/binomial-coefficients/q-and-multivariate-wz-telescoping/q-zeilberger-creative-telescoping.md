# q-Zeilberger creative telescoping algorithm and termination

Every $q$-proper hypergeometric term $F(n, k)$ over $K(q)$ ($q$ not a root of unity) admits a $q$-creative telescoping identity $\sum_{i=0}^I a_i(q^n) F(n+i, k) = G(n, k+1) - G(n, k)$ with $G(n, k) = R(q^n, q^k) F(n, k)$, computable by parameterized $q$-Gosper summation.

Let $K$ be a field of characteristic $0$, let $q$ be an indeterminate over $K$ (or a nonzero element of $K$ not a root of unity), and let $F(n, k)$ be a $q$-proper hypergeometric term over $K(q)$. Then:

1. **Existence of a $q$-telescoper:** There exist a nonnegative integer $I$ (bounded explicitly by the $q$-analogue of Sister Celine's theorem in terms of the slopes and quadratic exponents of $F$), polynomials $a_0, \dots, a_I \in K(q)[X]$ not all identically zero, and a rational certificate $R(X, Y) \in K(q)(X, Y)$ such that, setting $G(n, k) = R(q^n, q^k)\, F(n, k)$ (extended across removable boundary singularities),

$$
\sum_{i=0}^{I} a_i(q^n)\, F(n + i, k) = G(n, k + 1) - G(n, k)
$$

holds on the domain of definition.
2. **Algorithmic discovery:** Parameterized $q$-Gosper summation applied to $\sum_{i=0}^{I} a_i(q^n) F(n + i, k)$ in $k$ over the coefficient field $K(q, q^n)$ solves a finite homogeneous linear system for the coefficients of $y(q^k)$ and $a_0(q^n), \dots, a_I(q^n)$ and terminates at the minimal order $I$. When $F(n, \cdot)$ and $G(n, \cdot)$ have finite support in $k$, summing over $k \in \mathbb{Z}$ certifies the $q$-holonomic recurrence $\sum_{i=0}^{I} a_i(q^n)\, S(n + i) = 0$ for $S(n) = \sum_{k \in \mathbb{Z}} F(n, k)$.

## Depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [q-Gosper decision theorem for indefinite q-hypergeometric summation](q-gosper-decision-theorem.md)
- [Zeilberger's fast creative telescoping algorithm and termination](../wilf-zeilberger-creative-telescoping/zeilberger-fast-creative-telescoping.md)

## Proof depends on

- [Basic (q-) hypergeometric and q-proper terms](q-hypergeometric-term.md)
- [q-Gosper decision theorem for indefinite q-hypergeometric summation](q-gosper-decision-theorem.md)
- [Zeilberger's fast creative telescoping algorithm and termination](../wilf-zeilberger-creative-telescoping/zeilberger-fast-creative-telescoping.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§5, Theorem 5.1), <https://doi.org/10.1007/BF02100618>.
- T. H. Koornwinder, "On Zeilberger's algorithm and its $q$-analogue," *J. Comput. Appl. Math.* 48 (1993), 91–111 (§3–§4), <https://doi.org/10.1016/0377-0427(93)90317-5>.
- P. Paule and A. Riese, "A Mathematica $q$-analogue of Zeilberger's algorithm based on an algebraically motivated approach to $q$-hypergeometric telescoping," *Fields Inst. Commun.* 14, AMS (1997), 179–210 (§3), <https://doi.org/10.1090/fic/014/12>.
