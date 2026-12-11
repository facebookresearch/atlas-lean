# Fourier transform of integrable mixed partial derivatives

Let $k$ be a nonnegative integer and $f:\mathbb R^n\to\mathbb C$ be of class $C^k$. Assume that $\partial^\gamma f$ is integrable for every multi-index $\gamma$ of order $|\gamma|\le k$, including $\gamma=0$. For ordinary Lebesgue measure $m$, use the forward transform

$$
\widehat h(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-i\langle x,\xi\rangle}h(x)\,dm(x).
$$

Then for every $\xi\in\mathbb R^n$ and $\alpha\in\mathbb N^n$ with $|\alpha|=\sum_j\alpha_j\le k$,

$$
\widehat{\partial^\alpha f}(\xi)=\left(\prod_{j=1}^n(i\xi_j)^{\alpha_j}\right)\widehat f(\xi).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): order one, with respect to Euclidean volume.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](fourier-integral.md): take the character $x\mapsto e^{i\langle x,\xi\rangle}$ and scale Lebesgue measure by $(2\pi)^{-n/2}$.
- [Multi-index monomial](../integral-transforms/hausdorff-moment-problem/monomial-2.md): the real-coordinate factor is $\xi^\alpha$; the displayed complex multiplier is $i^{|\alpha|}\xi^\alpha$.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integrable domain unchanged by the inverse-character kernel](fourier-integral-convergent-iff.md): the kernel preserves integrability of each lower-order partial, and a coordinate derivative of the kernel introduces only a constant factor for fixed $\xi$.

## Expansion

Attach the coordinate integration-by-parts identity with integrable products, without compact support, in Driver’s Lemma 11.27 (p. 271), used repeatedly in the proof of (32.5), p. 685.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=699), UC San Diego lecture notes, June 9, 2003, §32.1, Theorem 32.3(7), equation (32.5) and its proof, printed p. 685; Notation 32.1, p. 683, and Definition 32.2, (32.2), p. 684, for the Fourier convention.
