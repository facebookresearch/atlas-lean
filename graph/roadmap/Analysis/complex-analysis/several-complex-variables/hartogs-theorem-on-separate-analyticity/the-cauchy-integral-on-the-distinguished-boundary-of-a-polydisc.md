# The Cauchy integral on the distinguished boundary of a polydisc

Let $D=D_1\times\cdots\times D_n\subset\mathbb C^n$ be a product of open discs of positive radii. Its distinguished boundary is $T=\partial D_1\times\cdots\times\partial D_n$, oriented by traversing each circle counterclockwise, in coordinate order. If $f:\overline D\to\mathbb C$ is continuous on $\overline D$ and holomorphic in $D$, then at each $z\in D$,

$$f(z)=\frac{1}{(2\pi i)^n}\int_T\frac{f(\zeta)\,d\zeta_1\wedge\cdots\wedge d\zeta_n}{\prod_{j=1}^{n}(\zeta_j-z_j)}.$$

Thus values on the product of the circles determine $f$ in the interior. For $n>1$ this product is only part of the topological boundary: every coordinate, not merely one coordinate, lies on its circle.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each disc uses the ordinary distance on the complex plane; the radii need not be equal.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity is required on the full closed polydisc, although only the distinguished boundary enters the integral.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): in Lebl’s Definition 1.1.2, holomorphy on the open polydisc means local boundedness and one-variable holomorphy in each coordinate with the other coordinates fixed in their open discs. Continuity on the closed polydisc ensures the boundedness here.
- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): after parametrization this is the real angular volume element; the complex circle derivatives supply its scalar factors.

## Proof depends on

- [Circle integrals of functions with simple poles](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): apply the one-variable Cauchy formula in each coordinate on smaller concentric circles enclosing $z$. For a holomorphic slice $h$, the kernel $h(\zeta)/(\zeta-z_j)$ has simple-pole coefficient $h(z_j)$ (zero if the singularity is removable).
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): the regular remainder in that calculation is the holomorphic divided difference $(h(\zeta)-h(z_j))/(\zeta-z_j)$ for $\zeta\ne z_j$, extended at $z_j$ by $h'(z_j)$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): identifies the angular product integral with its iterated integral.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): independent boundary step: expand the smaller radii to the stated ones. For fixed $z$, each denominator stays away from zero for all sufficiently large radii in the sequence, $f$ is bounded on the closed polydisc, and all circle velocities are bounded. The angular integrands converge pointwise by continuity and have a common constant majorant on the finite angular cube.

## Related topics

- [Iterated integral over a polydisc](hartogs-polydisc-integral.md): this is an iterated volume integral over the filled discs, not the contour integral over their boundary circles.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=16), v4.5 (December 9, 2026), §1.1, Theorem 1.1.4, printed p. 16; the iterated calculation (1.1) on p. 15 and the distinguished-boundary explanation and Figure 1.3 on p. 17. Theorem 1.1.4 states the boundary-continuous case. Exercise 1.1.1 asks for holomorphy of the bidisc slices obtained by fixing one coordinate on its circle; Exercise 1.1.2 asks for a proof of the stated formula. The passage to the boundary through smaller concentric tori here is an independent verification.
- Pinned Mathlib: [one-variable boundary-continuous Cauchy formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CauchyIntegral.lean#L569-L576) and [recursion for torus integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L238-L243).
