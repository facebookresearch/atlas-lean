# Almost-everywhere convergence of Gaussian averages

Let $n\ge 1$ be an integer and let $f:\mathbb R^n\to\mathbb C$ be a measurable representative of an $L^1$ function for Lebesgue measure. Write $|u|$ for the Euclidean norm of $u\in\mathbb R^n$. For each $x\in\mathbb R^n$ and real $\varepsilon>0$ the Gaussian average

$$
A_\varepsilon f(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-|u|^2/2}f(x+\sqrt{\varepsilon}\,u)\,du
$$

is absolutely convergent. For Lebesgue-almost every $x\in\mathbb R^n$,

$$
\lim_{\varepsilon\downarrow 0} A_\varepsilon f(x)=f(x).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Almost every point is a Lebesgue point, for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Teschl uses this almost-everywhere convergence without proof: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.1, paragraph after Lemma 7.7, p. 191 (not read; unverified).
- The proof is derived here.

## Related topics

- [Gaussian smoothing](../../partial-differential-equations/parabolic-equations/gaussian-smoothing/heat.md)
- [Pointwise recovery by concentrating Euclidean kernels](../../harmonic-analysis/fourier-transform/approximate-identities/pointwise-recovery-by-concentrating-euclidean-kernels.md)
