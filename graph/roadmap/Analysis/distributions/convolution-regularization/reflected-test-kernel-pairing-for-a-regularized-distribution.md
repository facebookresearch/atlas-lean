# Testing a distribution after mollification

Take a distribution $T$ on $\mathbb R^n$ and a smooth compactly supported kernel $k$ of integral one with support in the closed unit ball. For $\varepsilon>0$ set $k_\varepsilon(z)=\varepsilon^{-n}k(z/\varepsilon)$. Given $h\in C_c^\infty(\mathbb R^n;\mathbb C)$, define

$$
h_\varepsilon(y)=\int_{\mathbb R^n} k_\varepsilon(x-y)h(x)\,dx.
$$

Then $h_\varepsilon$ is a test function, and the regularized distribution acts on $h$ by

$$
\int_{\mathbb R^n}(T*k_\varepsilon)(x)h(x)\,dx=\langle T,h_\varepsilon\rangle.
$$

## Depends on

- [Convolution of a distribution with a compactly supported test function](convolution-of-a-distribution-with-a-test-function.md)
- [Mollifier Rescaled](../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Smoothness and derivatives of a distribution convolved with a test function](smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Test-function convergence of reflected-kernel Riemann sums](test-function-convergence-of-reflected-kernel-riemann-sums.md)

## Expansion


Use the reflected-kernel Riemann-sum lemma for the common compact support and uniform convergence of all derivatives. To finish the proof, apply continuity of the distribution to pass to the limit in the pairing, then use linearity and smoothness of the regularization to identify the paired sums as scalar Riemann sums for the integral.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=71), 1 December 2026, §6.2.1, (6.17)–(6.18) and Lemma 6.8, (6.19)–(6.20), p. 71; proof, (6.22)–(6.23), pp. 72–73.
