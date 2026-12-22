# Resultant of adjacent combinations of second-kind Chebyshev polynomials

Let $U_0(x)=1$, $U_1(x)=2x$, and $U_{j+1}(x)=2xU_j(x)-U_{j-1}(x)$ for $j\ge1$. For an integer $n\ge2$ and parameters $h,k$, form the two polynomials

$$
A(x)=U_n(x)+kU_{n-1}(x),\qquad B(x)=U_{n-1}(x)+hU_{n-2}(x).
$$

Use the resultant convention $\operatorname{Res}_x(A,B)=a^{\deg B}\prod_{A(\xi)=0}B(\xi)$, where $a$ is the leading coefficient of $A$ and the roots in the product are counted with multiplicity. For $h\ne0$ put $t=(1+hk)/(2h)$. The Dilcher–Stolarsky identity, as stated and proved by Gishe and Ismail, is

$$
\operatorname{Res}_x(A,B)=(-1)^{n(n-1)/2}\,2^{n(n-1)}\,h^n\bigl(U_n(t)-kU_{n-1}(t)\bigr).
$$

The equality is a polynomial identity in $h$ and $k$. At $h=0$ the right-hand side denotes its polynomial specialization after cancellation, not an evaluation of $t$ at zero denominator.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the polynomials in $x$ with parameters in their coefficients.
- [Coefficients of the Chebyshev polynomials of the second kind](chebyshev-u-coeff-eq-binomial-sum.md), for the normalization of $U_j$; Gishe–Ismail give its initial values and recurrence in §2, (2.1), p. 501.
- Gishe–Ismail, (1.1), p. 500, for the ordered resultant defined by the product of values of the second polynomial at the roots of the first.

## Proof depends on

- Gishe–Ismail, Theorem 1.1 and (1.3)–(1.4), p. 500: Schur's product formula for consecutive terms of a three-term recurrence, applied to $U_j+kU_{j-1}$ on p. 502.
- Gishe–Ismail, (2.2)–(2.3), p. 501, relate $B$ to two consecutive members of the family with parameter $k$. Their proof uses the parity of $U_j$ and its evaluation at $(k+k^{-1})/2$ to simplify the product (p. 502).

## Expansion

Formalize Theorem 2.1 with the resultant order in (1.1) and the polynomial interpretation of the specialization $h=0$.

## Sources

- K. Dilcher and K. B. Stolarsky's identity, as stated and proved in Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508. Resultant convention (1.1) and Schur's formula, p. 500; recurrence (2.1) and Theorem 2.1, p. 501; proof, pp. 501–502.
