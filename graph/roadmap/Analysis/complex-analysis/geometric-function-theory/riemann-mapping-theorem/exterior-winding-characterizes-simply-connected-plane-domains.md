# Exterior winding characterizes simply connected plane domains

For a nonempty connected open set $U\subseteq\mathbb C$, the following are equivalent:

1. Every continuous loop in $U$ can be deformed to a constant through continuous loops in $U$.
2. For every cycle $\Gamma$ in $U$ and every $p\in\mathbb C\setminus U$, its total index $n(\Gamma;p)$ is zero.

Here a cycle is a finite sum of closed piecewise $C^1$ paths with integer coefficients, with each path regular on its smooth pieces (including the one-sided velocities). The total index is $(2\pi i)^{-1}\int_\Gamma dz/(z-p)$, using the same coefficients in the integral. The first condition concerns all continuous loops; they need not be piecewise smooth. The second condition is vacuous for $U=\mathbb C$.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): a loop has equal endpoints.
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): simple connectivity is in its usual topological sense in the first condition.
- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): in a deformation through loops, the two endpoint values agree at each stage; their common value need not stay fixed.
- [Cauchy-type integral of a continuous density](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the index uses the constant density one, with normalization and summation over the paths of the cycle.

## Proof depends on

- [Exponential sheaf sequence and the first Chern class](../../../../AlgebraicGeometry/hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md): to verify the forward implication, on a simply connected $U$ the nowhere-zero holomorphic function $z\mapsto z-p$ has a single-valued holomorphic logarithm $L$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating $\exp L(z)=z-p$ gives $(z-p)L'(z)=1$.
- [Fundamental theorem of contour integration](../../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): on each smooth piece the integral of $dz/(z-p)$ is the endpoint difference of $L$. These differences telescope to zero on every closed path, before taking the signed sum.
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md): in the reverse implication, once a biholomorphism $f:U\to\mathbb D$ is obtained from the winding hypothesis for a proper domain, use its continuous inverse. The formula $H(t,s)=f^{-1}((1-s)f(\gamma(t)))$ contracts any continuous loop through loops in $U$. On the whole plane use $H(t,s)=(1-s)\gamma(t)$ directly.

## Expansion

Attach the Riemann mapping theorem in Lebl's homological sense: Theorem 6.3.1, p. 156, where "simply connected" is Definition 4.3.1, p. 99 (every cycle in $U$ has zero index about every point outside $U$). For a proper domain $U$ with that property it gives a biholomorphism $f:U\to\mathbb D$. Main's normalized Riemann mapping page assumes topological simple connectivity and cannot be used here. The remaining step is a proof of the theorem from these inputs.

## Related topics

- [Riemann mapping theorem](riemann-mapping-normalized.md): this version starts with topological simple connectivity. Using it to obtain the disc map from the exterior-index condition would assume the conclusion of the reverse implication.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=159), v1.10 (November 5, 2026), §6.3.2, Corollary 6.3.5 and proof, printed pp. 159–160. The cycle-index convention is Definition 4.3.1, p. 99; the loop convention and the forward implication are Definition 4.5.9 and Proposition 4.5.10, §4.5, p. 113. Lebl proves that implication by homotopy invariance of the exterior winding number. The logarithm argument above verifies the same vanishing directly. The converse uses the mapping theorem in the convention of Definition 4.3.1 and transports the disc contraction back to the domain.
