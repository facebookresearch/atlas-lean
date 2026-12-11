# Two-sided growth bound for a complex polynomial

Let $p(z)=\sum_{j=0}^{d}a_jz^j$ have complex coefficients, with $d\ge 0$ an integer and $a_d\ne 0$. There is a real number $R$ such that every $z\in\mathbb C$ with $|z|\ge R$ satisfies

$$
\frac{|a_d|}{2}\,|z|^d \le |p(z)| \le 2|a_d|\,|z|^d.
$$

Here $|w|$ denotes the Euclidean length of $w$ in the complex plane.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): the modulus is the usual norm on $\mathbb C$.

## Related topics

- [Tendsto inv cocompact](../geometric-function-theory/loewner-equation/properties-of-half-plane-capacity/tendsto-inv-cocompact.md)

## Expansion

Attach the limit at infinity of a finite sum of reciprocal powers with constant term $1$ (Exercise 3.6.12).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §5.3, Proposition 5.3.1, p. 85; the limit used in the proof is posed as an exercise in §3.6, Exercise 12, p. 54; §1.2, Definition 1.2.2, p. 5 (complex modulus).
