# Primitives of exterior Cauchy kernels characterize simple connectedness

Let $U$ be a domain in the complex plane. The following conditions are equivalent:

1. Every cycle in $U$ has winding number zero about every point outside $U$ (simple connectedness in the homology sense).
2. Every holomorphic function on $U$ has a single-valued holomorphic primitive on $U$.
3. Each nowhere-zero holomorphic $f$ on $U$ can be written $f=e^g$ with $g$ holomorphic on $U$.
4. For each $p\notin U$, the function $z\mapsto 1/(z-p)$ has a holomorphic primitive on $U$.
5. Every holomorphic function on $U$ has integral zero around every cycle in $U$.
6. For each $p\notin U$ and every cycle $\Gamma$ in $U$, one has $\int_\Gamma dz/(z-p)=0$.

A cycle is a chain equivalent, under integration against continuous functions, to a finite integer combination of closed piecewise $C^1$ paths, each regular on its smooth pieces: its derivative, including the one-sided velocities at the break points, is nowhere zero. A primitive of $f$ is a function $F$ with $F'=f$ throughout $U$; a different primitive may be chosen for each exterior point in condition 4.

## Depends on

- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md): the domain is nonempty, open and connected.
- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): the derivative defining a primitive is over the complex scalars.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the winding number at $p$ is the integral of the reciprocal kernel divided by $2\pi i$, with integer coefficients in the case of a chain.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): holomorphy and the logarithm in condition 3 are required on the entire domain; the logarithm need not be the principal one.

## Proof depends on

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](curve-integral-dslope-eq-zero-and-cauchy.md): under condition 1 every closed path in $U$ is homologous to zero. Apply Cauchy’s formula to $(z-b)f(z)$ at a point $b\in U$ off the path: its value at $b$ is zero, so the integral of $f$ vanishes. Add with the chain coefficients to get condition 5.
- [Is Piecewise C1 segment](../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-segment.md): under condition 5, integrate from a fixed base point along a polygonal path. Such paths reach all of $U$: the reachable set and its complement are relatively open because a small disc around any point contains the segments to its neighbors. Two paths with the same endpoints differ by a cycle, so they give the same value.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): appending the short segment from $z$ to $z+h$ shows that the difference quotient of the resulting function differs from $f(z)$ by at most $\sup_{w\in[z,z+h]}|f(w)-f(z)|$, which tends to zero. This gives condition 2.
- [Cont Diff On of differentiable On of is Open](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/cont-diff-on-of-differentiable-on-of-is.md): over the complex scalars, a holomorphic $f$ is smooth; in particular $f^{\prime}$ is holomorphic.
- [Regularity of operator inversion at an isomorphism](../../../calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md): nonzero complex scalars act as invertible multiplication operators on $\mathbb C$. Inverting and evaluating at $1$ gives the holomorphic reciprocal off zero, so $f^{\prime}/f$ is holomorphic when $f$ is nowhere zero.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): if $G^{\prime}=f^{\prime}/f$, differentiating $e^G/f$ gives zero.
- [A function with zero derivative on a region is constant](../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): from condition 2 take a primitive $G$ of $f^{\prime}/f$ for a nowhere-zero $f$. The quotient $e^G/f$ has derivative zero and is a nonzero constant, so adding a suitable constant to $G$ gives condition 3.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply condition 3 to $z-p$ and differentiate $e^{g(z)}=z-p$ to obtain $g^{\prime}(z)=1/(z-p)$, as in condition 4.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): a primitive’s endpoint differences telescope around each closed path in a representative of the cycle. Hence condition 4 implies condition 6, which is condition 1 by the winding number formula.

## Related topics

- [The reciprocal function has no antiderivative on an annulus](../contour-integrals-and-antiderivatives/not-exists-has-deriv-at-inv-on-annulus.md): an annulus around the origin fails the exterior-pole test already at the origin.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=101), v1.10 (November 5, 2026), §4.3, Proposition 4.3.6 and its proof, printed pp. 101–102. The homology convention is Definition 4.3.1, p. 99; the primitive construction and holomorphic logarithm are Theorem 4.3.3 and Corollary 4.3.4, pp. 100–101. For cycles and the winding integral see Definitions 3.2.5 and 4.1.1. Paths are regular in the sense of Definition 3.1.1, p. 52 (not read; unverified).
