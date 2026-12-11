# A double zero approached by nonreal roots

For each positive integer $n$, let $P_n(z)=z^2+1/n$. On $\mathbb R$ these polynomials have no zeros, although they converge uniformly to $x\mapsto x^2$, which has a double zero at the origin.

On $\mathbb C$ the same polynomials converge uniformly to $z\mapsto z^2$. The two zeros of $P_n$ are $i/\sqrt n$ and $-i/\sqrt n$. Thus, for every $\varepsilon>0$, the open disc $|z|<\varepsilon$ contains both zeros for all sufficiently large $n$. The real zero count fails to persist even though the nearby complex zeros account for the multiplicity of the limit.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the same polynomial is evaluated over the real and complex scalars.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): the order at zero of the limiting polynomial is two.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the neighborhood in which the complex zeros are counted is the open disc centered at zero.

## Proof depends on

- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md): the positive real square root gives the two displayed complex solutions. Their moduli are $1/\sqrt n$, tending to zero. On real inputs $x^2+1/n>0$, and on either field the error from the limit is the constant $1/n$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): the two distinct complex roots exhaust the roots of the quadratic.

## Related topics

- [Rouché's theorem on a disc](../rouch-s-theorem/rouche-closed-ball.md): the complex count is consistent with the disc comparison of $z^2$ and $z^2+1/n$; the real line alone has no such disc count.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=143), v1.10 (November 5, 2026), §5.4, Example 5.4.8, printed p. 143, following [Theorem 5.4.6, p. 142](https://www.jirka.org/ca/ca.pdf#page=142).
