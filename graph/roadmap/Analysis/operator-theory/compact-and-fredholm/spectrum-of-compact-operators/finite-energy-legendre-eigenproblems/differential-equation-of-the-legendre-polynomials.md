# Differential equation of the Legendre polynomials

For each integer $n\ge 0$, let $P_n$ be the unshifted Legendre polynomial with the Rodrigues normalization

$$
P_n(x)=\frac{1}{2^n n!}\frac{d^n}{dx^n}(x^2-1)^n.
$$

Then, for $-1<x<1$,

$$
-\frac{d}{dx}\bigl((1-x^2)P_n'(x)\bigr)=n(n+1)P_n(x).
$$

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md): the case of order zero.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): ordinary real differentiation, iterated zero times for the identity.

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): repeated differentiation of products of real polynomials.
- Polynomial differentiation of powers and agreement of the formal derivative with differentiation after evaluation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §8.1.1, (8.1.10)–(8.1.11), p. 271](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), University of Toronto, snapshot of 7 June 2021, PDF built 28 January 2026, for the differential identity and the normalization, respectively.
