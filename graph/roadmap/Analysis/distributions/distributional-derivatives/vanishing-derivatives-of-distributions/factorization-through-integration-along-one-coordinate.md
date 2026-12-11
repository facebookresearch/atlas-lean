# A distribution with one zero partial derivative factors through coordinate integration

Let $T\in\mathcal D'(\mathbb R^n)$ be a distribution: a continuous complex-linear functional on compactly supported smooth complex tests. Write $x=(y,z)$, with $z$ the last coordinate. The following conditions are equivalent:

- $\partial_z T=0$, that is, $T(\partial_z\varphi)=0$ for every test $\varphi$.
- There is a distribution $S\in\mathcal D'(\mathbb R^{n-1})$ such that for every $\varphi\in C_c^\infty(\mathbb R^n;\mathbb C)$,

    $$
    T(\varphi)=S(A_\varphi),\qquad A_\varphi(y)=\int_{\mathbb R}\varphi(y,z)\,dz.
    $$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the real and imaginary parts of a test function.
- [Variable-order neighbourhoods in the space of test functions](../../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Mixed Partial](../../spaces-of-test-functions/mixed-partial.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Compactly supported primitive after subtracting the coordinate integral](compactly-supported-primitive-of-a-corrected-test-function.md)
- [Tensor product of distributions](../../oscillatory-integrals-and-kernels/tensor-product-of-distributions.md)
- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): a test of integral one on the line.
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): continuity when adjoining the fixed test in the last coordinate.

## Expansion

Attach the differentiation rule for a tensor product from Kunzinger, Theorem 4.1.3(ii), p. 56, used for the implication from factorization to vanishing derivative.

## Sources

- Michael Kunzinger, [*Theory of Distributions*](https://www.mat.univie.ac.at/~mike/teaching/ss19/distributions.pdf#page=63), University of Vienna, summer term 2019, §4.1, Theorem 4.1.7, pp. 57–58, especially the evaluation on an arbitrary test following (4.1.10), p. 57; Definitions 1.1.1–1.1.2 and 1.1.6(i), pp. 1–3 (tests and distributions), and Definition 3.1.1, p. 27 (derivative).
