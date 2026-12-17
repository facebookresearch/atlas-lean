# A common local continuation radius along a limiting analytic disc

Let $U\subseteq\mathbb C^n$ be open. Suppose the closed analytic discs $\phi_k:\overline{\mathbb D}\to\mathbb C^n$ converge uniformly to a closed analytic disc $\phi$. Here a closed analytic disc is continuous on $\overline{\mathbb D}$ and nonconstant and holomorphic on $\mathbb D$. Assume

$$\phi_k(\overline{\mathbb D})\subseteq U\quad\text{for every }k,\qquad \phi(\partial\mathbb D)\subseteq U.$$

There is a radius $s>0$ such that, for every holomorphic $f:U\to\mathbb C$ and every $p\in\phi(\mathbb D)$, there is a holomorphic $F$ on the coordinate polydisc $\Delta_s(p)=\{z:\max_j|z_j-p_j|<s\}$ that agrees with $f$ on a nonempty open subset of $U\cap\Delta_s(p)$. The same radius works for all $f$ and all $p$; a single holomorphic extension on a neighborhood of the whole limiting image is not asserted.

In particular, if the limiting disc reaches outside $U$, then $U$ is not a domain of holomorphy.

## Depends on

- [Closed unit disc in the complex plane](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/closed-unit-disc.md): the uniform limit is on the closed parameter disc; its boundary image need not be the topological boundary of its image in the target.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): holomorphy and nonconstancy of each disc refer to the open parameter disc.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the maps are continuous up to the boundary.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the data and the extensions are holomorphic on their indicated open sets. A domain of holomorphy has no fixed pair of nonempty open sets across which all such data admit continuation: agreement on an open part of the overlap suffices.

## Proof depends on

- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): the limiting boundary image is compact in $U$, so the boundaries of all sufficiently close discs have a common positive polydisc collar with compact closure inside $U$.
- [Cauchy estimates on a polydisc, along complex lines](../holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le-of-po.md): the Cauchy estimates bound derivatives on those boundary images at a fixed radius. In the diagonal form, for every fixed direction $h$ of sup norm at most that radius, the degree-$j$ Taylor term $D^j f(q)[h,\ldots,h]/j!$ is bounded there independently of $j$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): compose each derivative coefficient with an approximating disc. Holomorphy on the parameter disc and continuity up to its circle carry the boundary bound to its interior.
- [The Taylor series of a holomorphic map converges to it](../holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md): at an interior image point the Taylor sum agrees with $f$ on a sufficiently small neighborhood. The bounds propagated from the boundary give convergence on a polydisc of a common radius, including when that polydisc crosses out of $U$.
- [Analytic On Nhd of tendsto Locally Uniformly On](../locally-uniform-limits-of-holomorphic-functions/analytic-on-nhd-of-tendsto-locally-unifo.md): on every strictly smaller polydisc the homogeneous Taylor terms are dominated by a geometric series. The sum is holomorphic there. Uniform closeness lets one center a smaller polydisc at the limiting image point while retaining a nearby point of agreement.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=52), v4.5 (December 9, 2026), §2.1, Theorem 2.1.7 (first continuity principle), printed pp. 52–53, including estimate (2.1) and Figure 2.3. For the closed analytic disc see [Definition 1.4.5, p. 34](https://www.jirka.org/scv/scv.pdf#page=34); for the extension criterion see [Definition 2.1.1, p. 47](https://www.jirka.org/scv/scv.pdf#page=47); the coefficient estimate used in the book is [Proposition 1.2.2, p. 22](https://www.jirka.org/scv/scv.pdf#page=22).
- Pinned Mathlib supplies [analyticity of iterated derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L277-L290).
