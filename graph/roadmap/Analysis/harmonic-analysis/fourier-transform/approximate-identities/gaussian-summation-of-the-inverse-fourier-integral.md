# Gaussian summation of the inverse Fourier integral at the origin

Suppose $f:\mathbb R^n\to\mathbb C$ is bounded, continuous and integrable. With Lebesgue measure, write its Fourier transform as

$$
\widehat f(\xi)=\int_{\mathbb R^n} f(y)e^{-iy\cdot\xi}\,dy.
$$

If $\widehat f$ is integrable as well, then the inverse integral at the origin recovers $f(0)$ both with Gaussian summation and without damping:

$$
\lim_{a\downarrow0}(2\pi)^{-n}\int_{\mathbb R^n}
    e^{-|a\xi|^2/4}\widehat f(\xi)\,d\xi
= f(0)
= (2\pi)^{-n}\int_{\mathbb R^n}\widehat f(\xi)\,d\xi.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Bounded functions](../../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Expansion

Attach the Euclidean Fourier dilation law (Kinnunen, Lemma 3.4(5)) and convergence at the origin against the rescaled Gaussian of mass one (proof of Theorem 3.14, Step 1).

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=78), Aalto University, 2025, §3.5, Theorem 3.14, printed p. 75 (hypotheses), and proof, Steps 1–3, pp. 75–77 (Gaussian limit at the origin, Step 3); §3.2, p. 68 (forward transform and Lemma 3.4(5)), and §3.4, Example 3.13, p. 74 (Gaussian transform).

## Related topics

- [Fourier inversion formula](../fourier-inv-fourier-eq.md): pointwise inversion without damping.
- [Fejér means of the Fourier integral converge in $L^1(\mathbb{R})$](tendsto-e-lp-norm-sub-fejer-mean.md): convergence in norm for a different summation method.
