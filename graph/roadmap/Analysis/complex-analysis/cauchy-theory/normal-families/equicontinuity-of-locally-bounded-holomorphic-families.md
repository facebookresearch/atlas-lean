# Equicontinuity of locally bounded holomorphic families

Let $U\subseteq\mathbb C$ be open and let $\mathcal F$ be a locally bounded family of holomorphic functions $U\to\mathbb C$. At each $p\in U$, the family is equicontinuous: for every $\varepsilon>0$ some $\delta>0$ works for all $f\in\mathcal F$, so $|f(z)-f(p)|<\varepsilon$ whenever $z\in U$ and $|z-p|<\delta$.

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open subsets of the plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field is $\mathbb C$.
- [Local boundedness of a family of functions](locally-bounded-family.md)
- [Equicontinuous set of functions into a uniform space](../../../../Topology/uniform-spaces/equicontinuity.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex line is the modulus.

## Proof depends on

- [Holomorphic functions are infinitely differentiable](../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): makes the derivative differentiable on the comparison disc.
- [Cauchy estimate for the first derivative on a ball](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-fderiv-le-of-forall-mem-closed-ball.md): for each $z$ in the open half-disc, the closed disc centered at $z$ of radius $r/2$ stays in the larger bounded disc. The derivative estimate there suffices for the uniform bound used along the segment.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): bounds the integral of the derivative along the segment by $(2M/r)|z-p|$.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): integrate $f^{\prime}$ along the segment from $p$ to $z$ in the half-disc to bound $|f(z)-f(p)|$ uniformly in the family.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=154), version 1.10 (November 5, 2026), §6.2, proof of Theorem 6.2.2, p. 154; equicontinuity at a point is Definition 6.1.3, p. 150. For Lebl’s contour calculation on the circle centered at $p$, see the [pinned first-derivative Cauchy formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/RemovableSingularity.lean#L130-L134).
