# Weighted decay of the Fourier transform from integrable derivatives

Let $k\ge0$ be an integer. Suppose $f:\mathbb R^n\to\mathbb C$ is $C^k$ and every mixed partial $\partial^\alpha f$ with $|\alpha|\le k$ belongs to $L^1(\mathbb R^n)$, including $f$ itself. Write

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{-i\langle x,\xi\rangle}f(x)\,dx
$$

with ordinary Lebesgue measure $dx$. The function $\xi\mapsto(1+|\xi|)^k\widehat f(\xi)$ is continuous and tends to zero as $|\xi|\to\infty$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): order one, with respect to Euclidean volume.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](fourier-integral.md): take the character $x\mapsto e^{i\langle x,\xi\rangle}$ and scale Lebesgue measure by $(2\pi)^{-n/2}$.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fourier transform of integrable mixed partial derivatives](fourier-transform-of-integrable-mixed-partials.md)
- [Finite norm le sum](../../not-yet-classified/standard/finite-norm-le-sum.md): on real coordinate vectors in the finite standard module over $\mathbb C$, this gives the Euclidean estimate $|\xi|\le\sum_j|\xi_j|$.
- [Multinomial theorem](../../../Probability/distributions/discrete/multinomial-distribution/sum-multinomial-real-eq-pow.md): expand the majorant $(1+\sum_j|\xi_j|)^k$.

## Expansion

Attach the Euclidean Riemann–Lebesgue lemma for each integrable mixed partial, Driver’s Lemma 11.28 (p. 271), applied in the proof of Theorem 32.3(7), p. 686.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=699), UC San Diego lecture notes, June 9, 2003, §32.1, Theorem 32.3(7), printed p. 685, and the weighted estimate in its proof, pp. 685–686; Notation 32.1, p. 683, and Definition 32.2, (32.2), p. 684.
