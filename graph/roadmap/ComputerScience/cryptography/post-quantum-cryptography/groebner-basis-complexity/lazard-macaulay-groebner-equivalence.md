# Lazard's equivalence between Macaulay reduction and Gröbner bases

For a homogeneous polynomial system $F = (f_1, \dots, f_m)$ over a field $k$ and a degree-compatible monomial order $\prec$, row-reducing the Macaulay matrices $\mathcal{M}_j(F)$ for $j \le d$ produces a $d$-Gröbner basis, and yields a full Gröbner basis once $d$ reaches the maximum degree of a minimal Gröbner basis.

Let $k$ be a field, $n \ge 1$, $\prec$ a degree-compatible monomial order on $k[x_1, \dots, x_n]$ (such as grevlex), and $F = (f_1, \dots, f_m)$ a finite tuple of homogeneous nonzero polynomials generating the homogeneous ideal $I = \langle f_1, \dots, f_m \rangle$. For any integer $d \ge 1$, let $I_d$ denote the degree-$d$ homogeneous component of $I$, and let $R_d$ be the set of nonzero polynomials corresponding to the nonzero rows of the reduced row echelon form of the homogeneous Macaulay matrix $\mathcal{M}_d(F)$ with columns ordered strictly decreasing by $\prec$.

**Theorem (Lazard, 1983).**

1. For every $d \ge 1$, the leading monomials of the rows in $R_d$ are pairwise distinct and equal the set of all degree-$d$ monomials in the initial ideal $\mathrm{in}_{\prec}(I)$.
2. Consequently, $\bigcup_{j=1}^d R_j$ is a $d$-Gröbner basis of $I$: every nonzero homogeneous $h \in I$ of degree at most $d$ has $\mathrm{LM}_{\prec}(h)$ divisible by $\mathrm{LM}_{\prec}(g)$ for some $g \in \bigcup_{j=1}^d R_j$.
3. If $D$ is at least the maximum degree of the elements of the reduced $\prec$-Gröbner basis of $I$, then $\bigcup_{j=1}^D R_j$ contains a Gröbner basis of $I$. For an affine system $F$, homogenizing each generator with an auxiliary variable $x_0$, computing a Gröbner basis of $\langle F^h \rangle$ via $\mathcal{M}_j(F^h)$ up to its maximal basis degree $D$ under grevlex with $x_0$ ordered last (or more generally under the homogenized order $\prec_h$ of a degree-compatible order $\prec$), and dehomogenizing at $x_0 = 1$ yields a $\prec$-Gröbner basis of $\langle F \rangle$.

## Proof sketch

Because columns of $\mathcal{M}_d(F)$ are ordered strictly decreasing under $\prec$, the pivot column of any nonzero row in reduced row echelon form is the leading monomial of the corresponding polynomial. The rows of $\mathcal{M}_d(F)$ span $I_d$ as a $k$-vector space, and Gaussian elimination preserves the row space while making pivot columns strictly distinct. Thus every nonzero $h \in I_d$ is a linear combination of rows of $R_d$ whose maximum pivot equals $\mathrm{LM}_{\prec}(h)$, proving (1) and (2). Statement (3) follows immediately from the definition of a Gröbner basis once $D$ covers all generators of $\mathrm{in}_{\prec}(I)$, and for affine systems dehomogenization preserves leading terms under the homogenized order $\prec_h$ of a degree-compatible order $\prec$ (which for grevlex coincides with grevlex with $x_0$ ordered last).

## Depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Initial ideal for a monomial order](../../../../RingTheory/ideals-and-constructions/initial-ideals-of-determinantal-ideals/initial-ideal.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)
- [Initial ideal for a monomial order](../../../../RingTheory/ideals-and-constructions/initial-ideals-of-determinantal-ideals/initial-ideal.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)
- [Buchberger's criterion](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis-of-s-polynomial.md)

## Sources

- D. Lazard, "Gröbner bases, Gaussian elimination and resolution of systems of algebraic equations", *EUROCAL 1983*, LNCS 162, Springer, 1983, Theorem 1 and Section 2 ([DOI 10.1007/3-540-12868-9_99](https://doi.org/10.1007/3-540-12868-9_99)).
- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015, Chapter 8, Section 4 (homogenization, $\prec_h$, and dehomogenizing Gröbner bases) ([DOI 10.1007/978-3-319-16721-3](https://doi.org/10.1007/978-3-319-16721-3)).
- M. Bardet, J.-C. Faugère, and B. Salvy, "On the complexity of the $F_5$ Gröbner basis algorithm", *Journal of Symbolic Computation* 70, 2015, Section 2 ([DOI 10.1016/j.jsc.2014.09.025](https://doi.org/10.1016/j.jsc.2014.09.025)).
