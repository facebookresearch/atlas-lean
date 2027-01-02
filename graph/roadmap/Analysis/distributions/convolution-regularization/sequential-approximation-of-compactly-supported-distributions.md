# Approximation of compactly supported distributions by test functions

For every compactly supported distribution $T$ on $\mathbb R^n$, there is a sequence $f_j\in C_c^\infty(\mathbb R^n;\mathbb C)$ such that

$$
\lim_{j\to\infty}\int_{\mathbb R^n} f_j(x)h(x)\,dx=\langle T,h\rangle
\qquad\text{for every } h\in C^\infty(\mathbb R^n;\mathbb C).
$$

For smooth $h$ this value is $\langle T,\chi h\rangle$, independent of the compactly supported smooth cutoff $\chi$ equal to one near the support of $T$ (Dyatlov, Theorem 4.6, pp. 47–48).

## Depends on

- [Complex Distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Distributional support](../support-of-a-distribution/the-closed-set-outside-which-tests-vanish.md)
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md): extends the pairing to smooth functions.
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Variable-order neighbourhoods in the space of test functions](../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Evaluation of a scalar-normalized affine pullback](../test-function-pullbacks/affine-scale-clm-apply.md): the dilates $k_\varepsilon(x)=\varepsilon^{-n}k(x/\varepsilon)$ for $\varepsilon>0$.
- [Support of a scalar-normalized affine pullback](../test-function-pullbacks/tsupport-affine-scale-clm-subset.md): the support bound for the dilates.
- [Smoothness and derivatives of a distribution convolved with a test function](smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Support bound for convolution of a distribution with a test function](support-of-a-test-function-regularization.md)
- [Testing a distribution after mollification](reflected-test-kernel-pairing-for-a-regularized-distribution.md): the pairing with the reflected average $h_\varepsilon$.
- [Pointwise recovery by concentrating Euclidean kernels](../../harmonic-analysis/fourier-transform/approximate-identities/pointwise-recovery-by-concentrating-euclidean-kernels.md): uniform convergence for continuous compactly supported data.
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md): the sequence criterion in terms of common compact support and uniform convergence of each derivative.
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md): compactness of the closed unit ball in $\mathbb R^n$.
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md): a smooth compactly supported cutoff equal to one on a prescribed compact set in the single-set case.

## Expansion

- Convergence in the test-function topology of the reflected averages $h_{1/j}$ to $h$ for every $h\in C_c^\infty(\mathbb R^n;\mathbb C)$, where $j\ge1$ and $k$ is a nonnegative smooth kernel of integral one supported in $\overline B(0,1)$.
- Convergence of $T*k_{1/j}$ to $T$ on compactly supported smooth tests (Theorem 6.7), with all supports contained in $\operatorname{supp}T+\overline B(0,1)$.
- The common-support implication of Proposition 4.15, p. 51: convergence of distributions on compactly supported smooth tests implies convergence on all smooth tests when one compact set contains the supports of every term and the limit.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=88), 1 December 2026, §8.1, Proposition 8.3, second proof, p. 88 (the sequence of smooth approximants); §6.2, p. 71 (density in the compact-support dual); §4.2, Definition 4.8, p. 48 (testing on smooth functions), and §2.1, (2.3)–(2.4), p. 28. See also [§4.2, Proposition 4.15](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=51), p. 51, for the common-support characterization of convergence in the compact-support dual.
