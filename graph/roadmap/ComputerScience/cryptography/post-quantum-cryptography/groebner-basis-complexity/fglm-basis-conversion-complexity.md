# FGLM basis-conversion algorithm and complexity

Given a Gröbner basis of a zero-dimensional ideal $I \subset k[x_1, \dots, x_n]$ of quotient dimension $D = \dim_k(k[x]/I)$ for one monomial order $\prec_1$, the FGLM algorithm computes the reduced Gröbner basis of $I$ for any other monomial order $\prec_2$ in $O(n D^3)$ field operations.

Let $k$ be a field, $n \ge 1$, and $I \subset R = k[x_1, \dots, x_n]$ a zero-dimensional ideal, so that the quotient $R/I$ has finite $k$-vector space dimension $D = \dim_k(R/I) < \infty$. Let $G_1$ be a reduced Gröbner basis of $I$ with respect to a monomial order $\prec_1$ (typically grevlex), and let $\prec_2$ be any second monomial order (typically pure lexicographic, for elimination and univariate root extraction).

**Theorem (Faugère–Gianni–Lazard–Mora, 1993).** The FGLM algorithm enumerates monomials in increasing $\prec_2$-order, computes their normal forms modulo $G_1$ as vectors in $k^D$ using the multiplication matrices of $x_1, \dots, x_n$ on $R/I$, and detects linear dependencies over $k$ to output the reduced $\prec_2$-Gröbner basis $G_2$ of $I$. The algorithm terminates and performs at most

$$
O(n D^3)
$$

arithmetic operations in $k$ (and requires $O(n D^2)$ storage). Consequently, solving a zero-dimensional polynomial system over $\mathbb{F}_q$ splits into a grevlex Gröbner basis computation followed by polynomial-in-$D$ FGLM conversion to lexicographic order and univariate root finding.

## Proof sketch

The normal forms modulo $G_1$ of the $D$ standard monomials under $\prec_1$ form a $k$-basis of $R/I$. Whenever FGLM tests the next $\prec_2$-smallest monomial $u$ not divisible by any already-found $\mathrm{LM}_{\prec_2}(g)$, its normal form is obtained by multiplying a previously reduced staircase element by one variable $x_j$ (costing $O(D^2)$ via the multiplication matrix of $x_j$). At most $D$ tested monomials are linearly independent (forming the $\prec_2$-staircase), and at most $n D$ border monomials $x_j \cdot b$ are linearly dependent (each giving a minimal generator of $G_2$ via incremental Gaussian elimination in $O(D^2)$). Thus at most $(n+1)D$ matrix-vector and elimination steps occur, totaling $O(n D^3)$ operations.

## Depends on

- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Monomial order](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/monomial-order.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)
- [Graded reverse lexicographic monomial order](graded-reverse-lexicographic-order.md)

## Proof depends on

- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Division algorithm for multivariate polynomials](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/division-algorithm.md)
- [Ideal membership by remainder zero](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/mem-iff-remainder-eq-zero.md)
- [Elimination Theorem](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/elimination.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- J.-C. Faugère, P. Gianni, D. Lazard, and T. Mora, "Efficient Computation of Zero-dimensional Gröbner Bases by Change of Ordering", *Journal of Symbolic Computation* 16(4), 1993, Sections 2–4, Theorem 4.1 ([DOI 10.1006/jsco.1993.1051](https://doi.org/10.1006/jsco.1993.1051)).
- D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in Mathematics 185, Springer, 2005, Chapter 2, Section 3 ([DOI 10.1007/b138611](https://doi.org/10.1007/b138611)).
