# Differential equation for associated Legendre functions of positive order

Let $m,n$ be integers with $1\le m\le n$. On $(-1,1)$ put $p(x)=1-x^2$ and let $v=P_n^m$ be the real associated Legendre function of degree $n$ and order $m$. Its ordinary derivatives satisfy

$$
-\frac{d}{dx}\bigl(p(x)v'(x)\bigr)+\frac{m^2}{p(x)}v(x)=n(n+1)v(x)
\qquad(-1<x<1).
$$

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Legendre polynomial eigenmodes](finite-energy-legendre-polynomial-basis.md): only the order-zero differential equation for $P_n$.
- [Evaluating the formal derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), University of Toronto, PDF of 28 January 2026, §8.1.1, p. 271, (8.1.10)–(8.1.13), for the ordinary and associated equations and the normalization of their solutions.
- NIST, *Digital Library of Mathematical Functions*, release 1.2.9 (15 December 2026), [§14.2(ii), (14.2.2) and the list of solutions](https://dlmf.nist.gov/14.2.ii) and [§14.7(ii), (14.7.10)](https://dlmf.nist.gov/14.7.E10). The interval function here is the Ferrers function $\mathsf{P}_n^m$ in that notation.
