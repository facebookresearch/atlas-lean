# Five zeros of a sextic in the open unit disc

The complex polynomial

$$
P(z)=z^6-5z^5+z^3-2
$$

has exactly five zeros in $\{z\in\mathbb C:|z|<1\}$, counted with multiplicity.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the coefficients lie in $\mathbb C$.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Number of zeros in the open unit disc](../../zeros-of-polynomials/zeros-of-random-sign-polynomials/disc-root-count.md)

## Proof depends on

- [Rouché's theorem on a disc](rouche-closed-ball.md): Cain takes $-5z^5$ as the comparison polynomial on the unit circle.
- [Meromorphic Order At eval](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval.md): the comparison polynomial has a zero of order five at the origin.

## Expansion

- Prove that $|z^6+z^3-2|\le 4$ for every complex $z$ with $|z|=1$ (Cain, 2001, §11.2, worked example, p. 11.4).
- Prove that $|-5z^5|=5$ for every complex $z$ with $|z|=1$ (Cain, 2001, §11.2, worked example, p. 11.4).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 11](https://cain.math.gatech.edu/winter99/ch11.pdf#page=4), §11.2, worked example immediately after the proof of Rouché’s theorem, printed p. 11.4. For counting zeros with multiplicity, see §11.1, printed p. 11.3.
