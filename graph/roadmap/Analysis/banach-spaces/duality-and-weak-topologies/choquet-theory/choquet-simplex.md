# Choquet simplex

Let $K$ be a nonempty compact convex subset of a Hausdorff locally convex real
topological vector space. We call $K$ a **Choquet simplex** if every $x\in K$
has exactly one representing probability measure that is maximal in the
Choquet order.

Use nonnegative Radon measures on $K$ with its Borel $\sigma$-algebra. A
probability measure $\mu$ represents $x$ (its barycenter) if

$$
\int_K a(y)\,d\mu(y)=a(x)
\quad\text{for every continuous affine }a:K\to\mathbb R.
$$

The Choquet order compares measures by continuous convex functions:

$$
\mu\preceq\nu \quad\Longleftrightarrow\quad
\int_K f\,d\mu\leq\int_K f\,d\nu
\quad\text{for every continuous convex }f:K\to\mathbb R.
$$

Maximality means that any nonnegative Radon measure $\nu$ on $K$ with
$\mu\preceq\nu$ equals $\mu$.

## Depends on

- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [A convex neighbourhood basis at every point](../../../../Topology/topological-modules/local-convexity-via-convex-neighbourhoods/a-convex-neighbourhood-basis-at-every-point.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integrals of real-valued tests.

## Proof depends on

None.

## Sources

- O. F. K. Kalenda and J. Spurný, *On simpliciality of function spaces not containing constants*, Journal of Functional Analysis 288 (2025), 110756. [arXiv:2401.16100v2](https://arxiv.org/abs/2401.16100v2), §2, pp. 2–3 (measure conventions, barycenter and Choquet order) and p. 4, immediately before Fact 2.2 (simplex).
