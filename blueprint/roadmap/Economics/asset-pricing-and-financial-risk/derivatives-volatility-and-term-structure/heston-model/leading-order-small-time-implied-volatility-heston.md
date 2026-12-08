# Leading-order small-time implied volatility in the Heston model

For the Legendre transform $\Lambda^*$ of the [limiting cumulant generating function](heston-limiting-cumulant-generating-function.md) of the Heston
model, define

$$
\sigma_0(x) = \frac{|x|}{\sqrt{2\Lambda^*(x)}}\qquad\text{for } x \in \mathbb{R}\setminus\{0\},
$$

which is a positive real number because $\Lambda^*(x) > 0$ for $x \ne 0$ ([maximizer in the Legendre transform](maximizer-in-the-legendre-transform-of-the-heston-function.md)).

## Depends on

- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)
- [Maximizer in the Legendre transform of the Heston limiting function](maximizer-in-the-legendre-transform-of-the-heston-function.md)

## Proof depends on

None. This page is a definition; the positivity of $\Lambda^*$ is the linked statement.

The source defines $\sigma_0$ together with the first-order coefficient

$$
a(x) = \frac{2\sigma_0^4(x)}{x^2}\log\bigl(A(x)/A_{\mathrm{BS}}(x, \sigma_0(x))\bigr),
$$

where $A$ comes from its
call-price expansion (Theorem 3.1); $a$ is not defined here, because $A$ involves a complex logarithm whose branch is not fixed on these
pages. The source states, citing Forde and Jacquier (2009), that $\sigma_0$ is the small-maturity limit of the implied volatility; that limit
is not stated on this page.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, (4.1) and Remark 4.1. Read in the authors' accepted manuscript (King's College London repository).
