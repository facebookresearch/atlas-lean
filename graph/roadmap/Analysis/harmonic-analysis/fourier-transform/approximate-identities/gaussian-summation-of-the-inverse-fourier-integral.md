# Gaussian summation of the inverse Fourier integral

Let $f\in L^1(\mathbb R^n;\mathbb C)$ and suppose its Fourier transform $\widehat f$ also belongs to $L^1(\mathbb R^n)$. Use ordinary Lebesgue measure and the convention

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n} e^{-iy\cdot\xi}f(y)\,dy.
$$

For each $x\in\mathbb R^n$, the Gaussian-damped inverse integrals have the pointwise limit

$$
\lim_{t\downarrow0}(2\pi)^{-n/2}\int_{\mathbb R^n}
   e^{ix\cdot\xi}e^{-t|\xi|^2/2}\widehat f(\xi)\,d\xi
= (2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi}\widehat f(\xi)\,d\xi.
$$

The function on the right is continuous, tends to zero as $|x|\to\infty$, and equals $f(x)$ for Lebesgue-almost every $x$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): the chosen character gives the negative phase in the forward transform; its inverse gives the positive phase for inversion.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md): applied with the normalization in Driver’s Example 32.4.

## Expansion

Attach the Euclidean Riemann–Lebesgue lemma, convergence of Gaussian convolution in $L^1(\mathbb R^n)$, and extraction of a subsequence converging almost everywhere to the $L^1$ limit (Driver, Lemma 11.28, Theorem 11.21(1), and Lemma 10.14 with Theorem 10.16, used for the identification in Theorem 32.12).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=703), UC San Diego lecture notes, June 9, 2003, §32.3, Theorem 32.12(1)–(2) and its proof, printed p. 689 (the Gaussian-damped integral); §32.1, Example 32.4, (32.7)–(32.8), p. 686; Notation 32.1, p. 683, and Definition 32.2, (32.2)–(32.3), p. 684.

## Related topics

- [Fourier inversion formula](../fourier-inv-fourier-eq.md): pointwise inversion for a continuous input.
- [Fejér means of the Fourier integral converge in $L^1(\mathbb{R})$](tendsto-e-lp-norm-sub-fejer-mean.md): a different summation method, with convergence in $L^1$ on the line.
