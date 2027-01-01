# A distribution with one zero partial derivative factors through coordinate integration

Fix an integer $n\ge1$. Let $T\in\mathcal D'(\mathbb R^n)$ be a distribution: a continuous complex-linear functional on compactly supported smooth complex tests. Write $x=(y,z)$, with $z$ the last coordinate. The following conditions are equivalent:

- $\partial_z T=0$, that is, $T(\partial_z\varphi)=0$ for every test $\varphi$.
- There is a distribution $S\in\mathcal D'(\mathbb R^{n-1})$ such that for every $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$,

    $$
    T(\varphi)=S(A_\varphi),\qquad A_\varphi(y)=\int_{\mathbb R}\varphi(y,z)\,dz.
    $$

## Depends on

- [Distribution Derivative](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/distribution-derivative.md)
- [Complex Distribution](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): $dz$ is Lebesgue measure on the line, which gives each interval its length.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compactly supported primitive after subtracting the coordinate integral](compactly-supported-primitive-of-a-corrected-test-function.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): a test of integral one on the line.
- [Variable-order neighbourhoods in the space of test functions](../../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md): the topology of the test space, the finest locally convex one for which every fixed-support inclusion is continuous.
- [Smoothness of compactly supported parameter integrals](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-parameter-integrals/cont-diff-integral-smul-comp-of-cont-dif.md): smoothness of the coordinate integral.
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): compactness of the projected support.
- [Integral of the derivative on a ray for a compactly supported function](../../../harmonic-analysis/real-variable-methods/integral-of-the-derivative-on-a-ray-for-a-compactly-supported-function.md): the integral of a compactly supported first derivative.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=63), University of Vienna, summer term 2019, §4.1, Theorem 4.1.7, pp. 57–58, especially the evaluation on an arbitrary test following (4.1.10), p. 57; Definitions 1.1.1–1.1.2 and 1.1.6(i), pp. 1–3 (tests and distributions), and Definition 3.1.1, p. 27 (derivative).
