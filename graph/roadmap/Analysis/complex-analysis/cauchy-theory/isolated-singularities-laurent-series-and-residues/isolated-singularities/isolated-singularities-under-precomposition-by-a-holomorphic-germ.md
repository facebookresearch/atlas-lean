# Isolated singularities under precomposition by a holomorphic germ

Suppose $f$ is holomorphic near $0$, satisfies $f(0)=0$ and is not constant on any neighborhood of $0$. Let $g$ be holomorphic on a punctured disc about $0$. On a sufficiently small punctured disc $g\circ f$ is defined and holomorphic, and its singularity at $0$ has the same type as that of $g$: removable, a pole, or essential. If $f'(0)\ne0$ and $g$ has a pole of order $k$, then $g\circ f$ has a pole of order $k$.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): all differentiability and all neighborhoods are complex one-dimensional; only the germ of the inner function at zero is relevant.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): a punctured disc is an open disc of positive radius with its center removed.
- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md), for the three types of singularity compared in the statement.
- [A pole is a quotient $g(z)/(z - z_0)^m$ with $g(z_0) \neq 0$](pole-as-quotient-by-a-power.md), for the order of a pole as the exponent $m$.
- [Multiplicity of a pole](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md): the order of a pole is its positive multiplicity, the negative of its signed meromorphic order.

## Proof depends on

- [A holomorphic function not identically zero has finitely many zeros in a disc](../finite-zeros-in-ball-of-not-identically.md): on a small closed disc in the domain of $f$ there are only finitely many zeros, so shrink until $0$ is its only zero there. By continuity shrink again so the image lies in the disc of definition of $g$ apart from the puncture.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the composite is holomorphic off zero. If $g$ extends holomorphically across zero, compose its extension with $f$ to fill the singularity. If $g$ has a pole, then $f(z)\to0$ through nonzero values as $z\to0$ off the origin, so $|g(f(z))|\to\infty$.
- [Open mapping theorem for Riemann surfaces](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md): every sufficiently small source disc centered at zero has open image under $f$ containing zero. After deleting the source center its image still contains a punctured target disc: each nonzero target point in that smaller disc has a preimage, and no such preimage is zero. This step does not require $f$ to be locally invertible.
- [Casorati–Weierstrass theorem](../casorati-weierstrass.md): when $g$ is essential, the image under $g$ of each such punctured target disc is dense in $\mathbb C$. Hence $g\circ f$ has dense image on every sufficiently small punctured source disc. A holomorphic filling would give a bounded image on a small disc, while a pole would omit a neighborhood of zero there. Both are impossible.
- [The divided differences of a holomorphic function are holomorphic](differentiable-on-iterate-dslope.md): if $f'(0)\ne0$, write $f(z)=zv(z)$ with $v$ holomorphic and $v(0)=f'(0)\ne0$, using the first divided difference. For a pole of order $k$, $w^k g(w)$ extends to a holomorphic $h$ with $h(0)\ne0$. Then $z^k g(f(z))=h(f(z))/v(z)^k$ extends holomorphically with nonzero value at zero, so the pole order is exactly $k$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=128), v1.10 (November 5, 2026), §5.2. The preservation of singularity type and the pole-order assertion for a nonzero inner derivative are posed as an exercise in Exercise 5.2.16, printed p. 128. The pole factorization is given after Corollary 5.2.3 on p. 126; the essential case uses Theorem 5.2.7, p. 129, and open mapping (Theorem 5.5.1, p. 144).
