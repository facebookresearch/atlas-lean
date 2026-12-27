# The degree of a Hasse derivative

Let $f\in R[X]$ for a unital semiring $R$, let $k$ be a nonnegative integer, and write $D_k f$ for the Hasse derivative of order $k$. With $\deg_{\mathbb N}$ the natural degree, which assigns degree zero to the zero polynomial, $\deg_{\mathbb N}(D_k f)\leq\max(\deg_{\mathbb N}f-k,0)$.

## Idea

The Hasse derivative of order $k$ sends $X^n$ to $\binom nk X^{n-k}$, so it lowers every exponent by $k$ and kills the monomials of degree below $k$. Hence the degree drops by at least $k$, and every Hasse derivative of order above the degree vanishes. At order equal to the degree only the leading term survives, as its leading coefficient. The bound is an equality when, for every positive integer $m$, the map $a\mapsto m\cdot a$ on $R$ is injective; without that hypothesis a binomial coefficient can vanish in $R$ and the degree can drop further.

## Statements

- [An upper bound for the degree of a Hasse derivative](degree-bound.md)
- [Hasse derivatives vanish above the natural degree](above-the-degree.md)
- [The top Hasse derivative recovers the leading coefficient](leading-coefficient.md)
- [The exact degree of a Hasse derivative when repeated addition is injective](exact-degree.md)
