# A complex function limit in real coordinates

Let $a,b,U,V$ be real numbers and let $f$ be complex-valued on a punctured disc about $a+ib$. Write $f(x+iy)=u(x,y)+iv(x,y)$ with $u$ and $v$ real-valued. Then

$$
\lim_{z\to a+ib} f(z)=U+iV
\quad\Longleftrightarrow\quad
\lim_{(x,y)\to(a,b)}u(x,y)=U
\quad\text{and}\quad
\lim_{(x,y)\to(a,b)}v(x,y)=V.
$$

Both limits on the right use the full punctured Euclidean disc, not separate limits along the two coordinate axes. In each limit, every positive error tolerance must hold throughout some sufficiently small punctured disc.

## Depends on

- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): neighborhoods of a proposed finite limit are tested by open balls.
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md): the real-variable limits use the Euclidean plane.

## Proof depends on

- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): identifies complex modulus with Euclidean length.
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality bounds the length of a difference by the sum of the two component errors.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 2, [“Limits”](https://complex-analysis.com/content/limits.html), Theorem 2 (between Examples 1 and 2), the two displays for the limit of a function and the limits of its components.
