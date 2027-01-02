# Rational roots of a monic integer quadratic are integers

Let $c,d\in\mathbb Z$ with $d>0$, and set $f(x)=x(x+d)+c\in\mathbb Z[x]$. Regard $f$ as a polynomial over $\mathbb Q$. For every $r\in\mathbb Q$, if $f(r)=0$, then $r\in\mathbb Z$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for evaluating the integer polynomial at a rational number.

## Proof depends on

- [Integrality via the coefficients of the minimal polynomial](../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/is-integral-iff-coeff-mem-range.md), applied over $\mathbb Z\subset\mathbb Q$.

## Proof

A root $r$ of $f$ is integral over $\mathbb Z$ because $f$ is monic with integer coefficients. As $r$ is rational, its monic minimal polynomial over $\mathbb Q$ is $x-r$. The integrality criterion puts its constant coefficient $-r$ in $\mathbb Z$, so $r$ is an integer.

## Sources

- Lenny Jones and Alicia Lamarche, [*The irreducibility of polynomials related to a question of Schur*](https://msp.org/involve/2016/9-3/involve-v9-n3-p09-s.pdf), *Involve* **9** (2016), no. 3, 453–464. This is the monic rational-root step in the deduction of Theorem 3.2(1), printed p. 457, from Proposition 3.1, printed p. 456, in the case $m=2$.
