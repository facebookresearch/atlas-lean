# Approximation of compactly supported distributions by test functions

Let $U\subseteq\mathbb R^n$ be open and let $T\in\mathcal D'(U)$ have support contained in a compact subset of $U$. There is a sequence $g_m\in C_c^\infty(U;\mathbb C)$ such that, for every $\psi\in C_c^\infty(U;\mathbb C)$,

$$
 \lim_{m\to\infty}\int_U g_m(x)\psi(x)\,dx=\langle T,\psi\rangle.
$$

One can take the tail of the mollifications of $T$ (extended to $\mathbb R^n$ using a cutoff equal to one near its support); their supports lie inside $U$ for all sufficiently large $m$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Variable-order neighbourhoods in the space of test functions](../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md): the complex-valued smooth tests of compact support carry their usual test-function topology.
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md): a distribution here is a continuous complex-linear functional on the test space.
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Mollifier Rescaled](../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md): isotropic rescaling with total mass unchanged.

## Proof depends on

- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Smoothness and derivatives of a distribution convolved with a test function](smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Support bound for convolution of a distribution with a test function](support-of-a-test-function-regularization.md)
- [Testing a regularized distribution with the reflected kernel](reflected-test-kernel-pairing-for-a-regularized-distribution.md)
- [Standard Friedrichs mollifier on Euclidean space](../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): a smooth even kernel of integral one and shrinking support.
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Expansion

Attach convergence of the mollified test function to the original test in every derivative on a fixed compact set, as used in Driver’s proof of Theorem 35.5, p. 767.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=777), UC San Diego lecture notes, June 9, 2003, §35.1, Theorem 35.5, p. 766, and its cutoff and mollification proof, p. 767; §34.1, Definition 34.4, p. 726 (testing convergence); §34.4, Lemma 34.41, p. 741 (cutoff pairing).
