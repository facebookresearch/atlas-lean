# The Dilcher–Stolarsky resultant for adjacent Chebyshev combinations

For $n\ge 2$ an integer let $U_0=1$, $U_1=2X$ and $U_{j+2}=2XU_{j+1}-U_j$. With parameters $h,k$ form

$$
A=U_n+kU_{n-1},\qquad B=U_{n-1}+hU_{n-2}.
$$

Use the ordered resultant with the actual degrees: for leading coefficient $a$ of $A$ the convention is $a^{\deg B}\prod_{A(\xi)=0}B(\xi)$, including each root with its multiplicity. For $h\ne 0$ write $t=(1+hk)/(2h)$. Then

$$
\operatorname{Res}_X(A,B)=(-1)^{n(n-1)/2}2^{n(n-1)}h^n
\bigl(U_n(t)-kU_{n-1}(t)\bigr).
$$

This is an identity of polynomials in $h,k$ and holds for all complex parameter values. At $h=0$ specialize the polynomial obtained after cancellation on the right, not the expression for $t$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Second-kind Chebyshev polynomials at integer indices](second-kind-chebyshev-recurrence.md)
- [Adjacent combinations of second-kind Chebyshev polynomials](adjacent-second-kind-chebyshev-combinations.md)
- [Resultant as a Sylvester determinant](../../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [A resultant by evaluation at the roots of the first polynomial](../../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-by-evaluation-at-the-roots.md)

## Proof depends on

- [Degree of the second-kind Chebyshev polynomials](degree-of-second-kind-chebyshev-polynomials.md)
- [Leading coefficient of the second-kind Chebyshev polynomials](leading-coefficient-of-second-kind-chebyshev-polynomials.md)
- [Coefficients of the Chebyshev polynomials of the second kind](chebyshev-u-coeff-eq-binomial-sum.md), for expanding the polynomial in the two parameters before specialization.
- [Product at the roots for a common Chebyshev parameter](product-for-the-same-chebyshev-parameter.md)
- [Changing the parameter in the lower Chebyshev combination](changing-the-lower-chebyshev-parameter.md)
- [Parity of the second-kind Chebyshev polynomials](second-kind-chebyshev-parity.md)
- [Second-kind Chebyshev values at a reciprocal sum](second-kind-chebyshev-at-a-reciprocal-sum.md)
- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for the complex roots.
- [Four criteria for an algebraically closed field](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md)
- [The factor theorem for a linear polynomial](../../polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md), for polynomial identities from agreement away from exceptional parameters.

## Sources

- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, attribution to K. Dilcher and K. B. Stolarsky, p. 500; (1.1), Theorem 1.1 and (1.3)–(1.4), p. 500; (2.1), Theorem 2.1 and proof including (2.2)–(2.3), pp. 501–502.
