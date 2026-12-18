# Approximation of compactly supported distributions by test functions

For every compactly supported distribution $T$ on $\mathbb R^n$, there is a sequence $f_j\in C_c^\infty(\mathbb R^n;\mathbb C)$ such that

$$
\lim_{j\to\infty}\int_{\mathbb R^n} f_j(x)h(x)\,dx=\langle T,h\rangle
\qquad\text{for every } h\in C^\infty(\mathbb R^n;\mathbb C).
$$

For smooth $h$ this value is $\langle T,\chi h\rangle$, independent of the compactly supported smooth cutoff $\chi$ equal to one near the support of $T$ (Dyatlov, Theorem 4.6, pp. 47–48).

## Depends on

- [Complex Distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/tempered-distributions-and-tempered-holomorphic/tempered-distribution-section-models/complex-distribution.md)
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md): extends the pairing to smooth functions.
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Variable-order neighbourhoods in the space of test functions](../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Smoothness and derivatives of a distribution convolved with a test function](smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Support bound for convolution of a distribution with a test function](support-of-a-test-function-regularization.md)
- [Testing a distribution after mollification](reflected-test-kernel-pairing-for-a-regularized-distribution.md)

## Expansion

Attach the common-support cutoff step of Proposition 4.15, p. 51, to the compact-test convergence in Theorem 6.7: for $f_j=T*k_{1/j}$ all supports lie in $\operatorname{supp}T+\overline B(0,1)$, so a single cutoff equal to one near that compact set turns each smooth test into a compactly supported one without changing any pairing.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=88), 1 December 2026, §8.1, Proposition 8.3, second proof, p. 88 (the sequence of smooth approximants); §6.2, p. 71 (density in the compact-support dual); §4.2, Definition 4.8, p. 48 (testing on smooth functions), and §2.1, (2.3)–(2.4), p. 28. See also [§4.2, Proposition 4.15](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=51), p. 51, for the common-support characterization of convergence in the compact-support dual.
