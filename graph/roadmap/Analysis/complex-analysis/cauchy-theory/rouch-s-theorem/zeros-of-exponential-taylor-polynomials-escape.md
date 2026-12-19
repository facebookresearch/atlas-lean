# Zeros of exponential Taylor polynomials escape every fixed disc

For $n\ge0$, let $E_n$ be the complex polynomial

$$
E_n(z)=\sum_{k=0}^{n}\frac{z^k}{k!},
$$

where $0!=1$ and $k!=1\cdot2\cdots k$ for $k\ge1$. For every real radius $R\ge0$, there is an integer $N$ such that whenever $n>N$, every complex zero $w$ of $E_n$ satisfies $|w|>R$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the truncation includes the term of degree $n$.
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md): the excluded disc is centered at zero and includes its boundary.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm of a complex number is its modulus.

## Proof depends on

- [Hurwitz’s theorem on zeros in a disc](../normal-families/hurwitz-zero-count.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the analytic limit has the indicated Taylor coefficients.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): applied to the modulus of the limit on a circle.
- [Rouché's theorem on a disc](rouche-closed-ball.md): the comparison underlying Cain’s zero-count argument for uniformly converging functions.

## Expansion

- Prove that on every bounded subset of $\mathbb C$ the polynomials $E_n$ converge uniformly to the complex exponential as $n\to\infty$ (stated without proof in Cain, 2001, §11.2, worked example, p. 11.5).
- Prove that $e^z\neq 0$ for every complex $z$ (stated without proof in Cain, 2001, §11.2, worked example, p. 11.5).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 11](https://cain.math.gatech.edu/winter99/ch11.pdf#page=5), §11.2, worked example following the Hurwitz zero-count argument, printed p. 11.5; the argument starts on p. 11.4.

## Related topics

- [Odd Taylor polynomials of the exponential have exactly one real zero](../../../real-functions/differential-calculus/exists-unique-sum-pow-div-factorial-eq-z.md): this counts real roots at odd degrees rather than locating all complex roots as the degree increases.
