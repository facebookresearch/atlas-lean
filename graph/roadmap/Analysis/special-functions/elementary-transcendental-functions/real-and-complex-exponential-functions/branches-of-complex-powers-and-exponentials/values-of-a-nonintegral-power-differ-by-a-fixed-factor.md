# Values of a nonintegral power differ by a fixed factor

Fix $b\in\mathbb C\setminus\mathbb Z$ and $z\ne0$. The values of $z^b$ are $\exp\bigl(b(\operatorname{Log}z+2\pi i n)\bigr)$ for $n\in\mathbb Z$. Two values with indices $n$ and $n+1$ differ by the factor $\exp(2\pi i b)$, and this factor is not $1$. Hence at every nonzero base the power has at least two distinct values.

## Depends on

- [Values of a multivalued complex power](values-of-a-multivalued-complex-power.md): the integer indexes the logarithms used for the values.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../principal-logarithm-holomorphic.md): the principal logarithm on the slit plane; on the negative real axis the principal value in the display is $\operatorname{Log}z=\ln|z|+i\pi$.

## Proof depends on

- [The exponential product law](../../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): for complex scalars viewed as one-by-one matrices, adding $2\pi i b$ to the exponent multiplies the value by $\exp(2\pi i b)$.

## Expansion

Attach the period test for the exponential in chapter 2, “The Logarithmic Function,” Example 2; applied to $2\pi i b$, it rules out multiplier $1$ when $b\notin\mathbb Z$.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 3, [“The Complex Power Function”](https://complex-analysis.com/content/power_function.html), for the integer-indexed power values and multivaluedness when the exponent is not an integer; chapter 2, [“The Logarithmic Function,” Example 2](https://complex-analysis.com/content/logarithmic_function.html#section1), for all logarithms of $1$.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*, ed. 1.6, §3.4, Proposition 3.4.2(a), p. 48](https://matthbeck.github.io/papers/complex.pdf#page=58), for the exponential addition law. Its specialization to consecutive exponents in Ponce Campuzano’s display gives the factor $\exp(2\pi i b)$; the display does not separately state that comparison.
