# Testing an equation in double-divergence form

Let $\Omega\subseteq\mathbb R^d$ be open. Consider the real scalar equation

$$\sum_{j,k=1}^d\partial_j\partial_k(a_{jk}u)+\sum_{j=1}^d\partial_j(b_ju)+cu=f.$$

For a continuous $u$, take measurable coefficients for which $a_{jk}u$, $b_ju$, $cu$ and $f$ are locally integrable. Its interior weak formulation is the identity

$$\int_\Omega u\left(\sum_{j,k=1}^d a_{jk}\,\partial_j\partial_k\varphi-\sum_{j=1}^d b_j\,\partial_j\varphi+c\varphi\right)dx=\int_\Omega f\varphi\,dx$$

for every real $\varphi\in C_c^2(\Omega)$. Both derivatives in each second-order term fall on the test function; no derivative of $u$ or of a coefficient occurs in the integral. For smooth coefficients and data the identity for all these tests is equivalent to the pointwise equation for a smooth $u$. There is no ellipticity assumption and no boundary condition.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): $C_c^2(\Omega)$ means twice continuously differentiable functions whose supports are compact subsets of $\Omega$.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): local integrability of the products makes every pairing finite on the compact support of a test.
- [The full derivative of a distribution](exists-fderiv-distribution.md): on smooth tests one distributional derivative transfers with a minus sign. It acts on the locally integrable product, not on a product of a discontinuous coefficient with an arbitrary distribution.

## Proof depends on

- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): in the smooth case move one derivative off each first-order product and two off each second-order product. A cutoff identically one near the test support allows integration by parts inside the open domain; there is no boundary term.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): smooth compactly supported cutoffs can be chosen inside any sign neighborhood. If the continuous residual were nonzero, testing with the square of a smooth bump which equals one near that point would contradict the integral identity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=356), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.1, worked Example 11.4.1, part 1, (11.4.1)–(11.4.2), p. 346. Example 11.4.1 does not specify minimal integrability hypotheses. The local integrability of the products and the right-hand side is imposed here to make each pairing finite; see [§11.1, Remark 11.1.2(c), (11.1.5), p. 332](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=342) for pairing a locally integrable function with a test.
