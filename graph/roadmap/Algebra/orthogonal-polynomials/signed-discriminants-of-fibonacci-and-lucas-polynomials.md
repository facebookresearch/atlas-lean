# Signed discriminants of the Fibonacci and Lucas polynomials

In $\mathbb Q[x]$, set $F_0=0$, $F_1=1$, $L_0=2$ and $L_1=x$. Extend both sequences by $P_{j+2}=xP_{j+1}+P_j$ for $j\geq 0$. Write $\operatorname{Disc}_x$ for the signed polynomial discriminant with respect to $x$: for a monic polynomial $P$ of positive degree $r$, the convention is $\operatorname{Disc}_x(P)=(-1)^{r(r-1)/2}\operatorname{Res}_x(P,P')$.

For every integer $n\geq2$, the Fibonacci polynomial has discriminant

$$\operatorname{Disc}_x(F_n)=(-1)^{(n-2)(n-1)/2}\,2^{n-1} n^{n-3}.$$

For every integer $n\geq1$, the Lucas polynomial has discriminant

$$\operatorname{Disc}_x(L_n)=(-1)^{n(n-1)/2}\,2^{n-1}n^n.$$

The power $n^{n-3}$ is read in $\mathbb Q$; at $n=2$ it is $1/2$.

## Depends on

- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with recurrence coefficients $x$ and $1$.
- [Polynomials in one variable over a semiring](../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Leibniz formula for the determinant](../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant convention underlying the resultant.

## Proof depends on

- [Binet's formula for Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/fib-binet.md)
- [Binet's formula for Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/lucas-binet.md)
- [Discriminant of $T^2 - XT - 1$](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/root-diff-sq.md), for the squared difference of the characteristic roots in the Fibonacci calculation.

## Expansion

Specialize the derivative identities of Theorem 6, the equal-index case of Theorem 3 and the auxiliary resultant in Lemma 20 to the two families in the proofs of Theorems 4 and 5 (p. 25).

## Related results

- [Pairwise resultants of the Fibonacci and Lucas polynomials](https://github.com/facebookresearch/atlas-lean/blob/4769c955c058993b1c7945231f7156281c225e79/graph/roadmap/Algebra/orthogonal-polynomials/fibonacci-and-lucas-polynomial-resultants.md) supplies the mixed resultant at equal indices, not either discriminant.
- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md) fixes the signed resultant convention.

## Sources

- Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez, [*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Florez/florez23.pdf), *Journal of Integer Sequences* **22** (2019), Article 19.4.4. Table 4, p. 7, gives the two classical discriminants (the Lucas row uses $D_n$); Table 6, p. 9, specifies the recurrences. See Theorems 4 and 5, p. 5, and their proofs on p. 25.
