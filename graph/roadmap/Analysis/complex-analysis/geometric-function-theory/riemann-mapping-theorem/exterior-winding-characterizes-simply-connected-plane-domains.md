# Exterior winding characterizes simply connected plane domains

For a nonempty connected open set $U\subseteq\mathbb C$, the following are equivalent:

1. Every continuous loop in $U$ can be deformed to a constant through continuous loops in $U$.
2. For every cycle $\Gamma$ in $U$ and every $p\in\mathbb C\setminus U$, its total index $n(\Gamma;p)$ is zero.

Here a cycle is represented by a finite integer sum of closed piecewise $C^1$ paths (Lebl, Definition 3.2.5, p. 61), with each path regular on its smooth pieces (including the one-sided velocities). The total index is $(2\pi i)^{-1}\int_\Gamma dz/(z-p)$, using the same coefficients in the integral. The first condition concerns all continuous loops; they need not be piecewise smooth. The second condition is vacuous for $U=\mathbb C$.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): a loop has equal endpoints.
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): simple connectivity is in its usual topological sense in the first condition.
- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): in a deformation through loops, the two endpoint values agree at each stage; their common value need not stay fixed.
- [Cauchy-type integral of a continuous density](../../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the index uses the constant density one, with normalization and summation over the paths of the cycle.

## Proof depends on

- [Exponential sheaf sequence and the first Chern class](../../../../AlgebraicGeometry/hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md): obtain a single-valued holomorphic logarithm of $z-p$ on the simply connected domain.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): identify the derivative of that logarithm with the winding integrand.
- [Fundamental theorem of contour integration](../../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): integrate the primitive’s derivative along the closed paths representing the cycle.
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md): transport the disc contraction to the proper domain using the inverse Riemann map.

## Expansion

Attach the Riemann mapping theorem for a proper plane domain with zero exterior index (Theorem 6.3.1, p. 156, with Definition 4.3.1, p. 99).

- Prove that if $U\subsetneq\mathbb C$ is a domain with $n(\Gamma;p)=0$ for every cycle $\Gamma$ in $U$ and every $p\in\mathbb C\setminus U$, and $z_0\in U$, then there is a biholomorphic map $f:U\to\mathbb D$ with $f(z_0)=0$ and $f'(z_0)>0$ (Lebl, 2026, §6.3.1, Theorem 6.3.1 and its proof, with Definition 4.3.1, pp. 99 and 156–158).
- Prove that if $f:U\to\mathbb D$ is a biholomorphism and $\gamma:[a,b]\to U$ is continuous with $\gamma(a)=\gamma(b)$, then $H(t,s)=f^{-1}\bigl((1-s)f(\gamma(t))\bigr)$ deforms $\gamma$ in $U$ through continuous loops to the constant loop at $f^{-1}(0)$ (Lebl, 2026, §6.3.2, proof of Corollary 6.3.5, p. 160).

## Related topics

- [Riemann mapping theorem](riemann-mapping-normalized.md): this version starts with topological simple connectivity. Using it to obtain the disc map from the exterior-index condition would assume the conclusion of the reverse implication.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=159), v1.10 (November 5, 2026), §6.3.2, Corollary 6.3.5 and proof, printed pp. 159–160. The cycle-index convention is Definition 4.3.1, p. 99; the loop convention and the forward implication are Definition 4.5.9 and Proposition 4.5.10, §4.5, p. 113. Lebl proves that implication by homotopy invariance of the exterior winding number. The logarithm argument above verifies the same vanishing directly. The converse uses the mapping theorem in the convention of Definition 4.3.1 and transports the disc contraction back to the domain.
