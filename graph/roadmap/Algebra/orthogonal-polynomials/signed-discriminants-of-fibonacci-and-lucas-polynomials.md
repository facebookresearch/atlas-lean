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
- [Resultant as a Sylvester determinant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md), for the signed resultant convention in the definition of the discriminant.
- [Leibniz formula for the determinant](../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant convention underlying the resultant.

## Proof depends on

- [Formal derivatives of Fibonacci and Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/formal-derivatives-of-fibonacci-and-lucas-polynomials.md)
- [Fibonacci resultant at the repeated characteristic root](../../NumberTheory/linear-recurrences/fibonacci-polynomials/resultant-at-the-repeated-characteristic-root.md)
- [Resultant of a Lucas polynomial and a Fibonacci polynomial](resultant-of-a-lucas-and-a-fibonacci-polynomial.md): the equal-index value is $2^{n-1}$.
- [Interchanging the polynomials in a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md): $n(n-1)$ is even.
- [The resultant as a product of evaluations](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md): use the roots with multiplicity in a splitting field.

## Expansion

Check the specialization of Theorems 3 and 6 and Lemma 20 in the proofs of Theorems 4
and 5, p. 25. Keep the resultant sign separate from the discriminant sign and check
$F_2$ and $L_1$ directly.

## Sources

- Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez, [*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Florez/florez23.pdf), *Journal of Integer Sequences* **22** (2019), Article 19.4.4. Table 4, p. 7, gives the two classical discriminants (the Lucas row uses $D_n$); Table 6, p. 9, specifies the recurrences. See Theorems 4 and 5, p. 5, and their proofs on p. 25.
