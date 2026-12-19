# Centered sharp maximal bound by the gradient maximal function

**Lemma (Kinnunen, §5.5, (5.52), p. 150, with maximal order zero and no radius cutoff).** Let $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ be real valued, and use the Euclidean norm $|\nabla u|$ of its weak gradient. For a bounded measurable set $A$ of positive Lebesgue measure, write $u_A=|A|^{-1}\int_A u$. With $B(z,r)$ denoting the open ball centered at $z$ of radius $r$, define

$$
u_1^\#(z)=\sup_{r>0}\frac{1}{r|B(z,r)|}\int_{B(z,r)}|u-u_{B(z,r)}|,\qquad M(|\nabla u|)(z)=\sup_{r>0}\frac{1}{|B(z,r)|}\int_{B(z,r)}|\nabla u|.
$$

There is a constant $C(n)>0$ depending only on $n$ such that $u_1^\#(z)\le C(n)M(|\nabla u|)(z)$ for every $z\in\mathbb R^n$.

To see this using the cube Poincaré argument of Theorem 3.12, fix $B=B(z,r)$ and let $Q$ be the concentric cube of side length $2r$. The triangle inequality gives $\int_B|u-u_B|\le 2\int_B|u-u_Q|\le 2\int_Q|u-u_Q|$. On $Q$, the mean of $|u-u_Q|$ is at most the double mean of $|u(a)-u(b)|$ over $a,b\in Q$. For smooth $u$, change one coordinate at a time from $a$ to $b$ and bound each change by the integral of the corresponding absolute partial derivative over that coordinate interval. Averaging over $a,b$ yields a bound by $2r$ times the sum of the means of the absolute partial derivatives on $Q$. The bound passes to general $u$ by smooth approximation in $W^{1,1}(Q)$, since the functions, their means, and their first derivatives converge in $L^1(Q)$, as in Theorem 3.12(2).

Consequently $\int_B |u-u_B|\le C(n)r\int_Q|\nabla u|$. The cube is contained in $B(z,2\sqrt n\,r)$, whose volume divided by $|B|$ depends only on $n$. Dividing by $r|B|$ now bounds the ball oscillation quotient by $C(n)M(|\nabla u|)(z)$. Taking the supremum over $r$ proves the claim.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, Definition 5.51 and (5.52), p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153), and [Theorem 3.12 and its proof, pp. 70–71](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73).
