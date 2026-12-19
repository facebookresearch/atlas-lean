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

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): for $a>0$ the substitution $x=ay$ has Jacobian $a^n$. Thus the transform of $a^{-n}K(x/a)$ is $\widehat K(a\xi)$ in the displayed convention, and the dilation preserves mass. For $K(x)=\pi^{-n/2}e^{-|x|^2}$ its mass outside a fixed radius $r$ after dilation is the original mass outside $r/a$.
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md): in the linked convention evaluate at $w=\xi/(2\pi)$. Then $\widehat K(\xi)=e^{-|\xi|^2/4}$ and $K$ has mass one. For Kinnunen’s $g_a(\xi)=(2\pi)^{-n}e^{-|a\xi|^2/4}$ the transform is $K_a(x)=a^{-n}K(x/a)$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the Gaussian tail outside $r/a$ tends to zero. In the spatial error, continuity at zero bounds the difference on the ball and $2\sup|f|$ bounds it off the ball. On the frequency side the Gaussian damping is bounded by one, so $|\widehat f|$ is an integrable majorant.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the pairing $\int\widehat f\,g_a=\int f\,\widehat g_a$ follows by exchanging the integrals, justified by $\|f\|_1\|g_a\|_1<\infty$.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=78), Aalto University, 2025, §3.5, Theorem 3.14, printed p. 75 (hypotheses), and proof, Steps 1–3, pp. 75–77 (Gaussian limit at the origin, Step 3); §3.2, p. 68 (forward transform and Lemma 3.4(5)), and §3.4, Example 3.13, p. 74 (Gaussian transform).

## Related topics

- [Fourier inversion formula](../fourier-inv-fourier-eq.md): pointwise inversion without damping.
- [Fejér means of the Fourier integral converge in $L^1(\mathbb{R})$](tendsto-e-lp-norm-sub-fejer-mean.md): convergence in norm for a different summation method.
