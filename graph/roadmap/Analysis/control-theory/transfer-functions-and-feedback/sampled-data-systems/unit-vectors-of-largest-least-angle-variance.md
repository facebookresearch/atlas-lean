# A unit vector has least angle variance $\pi^2/3$ for a unitary exactly when its orbit under the unitary is orthonormal, and such vectors need not exist when the spectrum is the whole circle

Let $H$ be a nonzero complex Hilbert space, with inner product linear in the second slot, and let $U$ be a unitary operator on $H$. Write $\mathbb T=\mathbb R/2\pi\mathbb Z$ and let $E_U$ be the projection-valued measure of $U$ carried to angles by $\theta\mapsto e^{-i\theta}$, so that $U=\int e^{-i\theta}\,dE_U(\theta)$. For a unit vector $f$ let $\mu_f(B)=\|E_U(B)f\|^2$ for Borel $B\subseteq\mathbb T$, a Borel probability measure with $\langle f,U^nf\rangle=\int e^{-in\theta}\,d\mu_f(\theta)$ for $n\in\mathbb Z$. For $c\in\mathbb R$ write $d(\theta,c)=\min_{k\in\mathbb Z}|\theta-c+2\pi k|$, for any representative of $\theta$, and $\Phi_f(c)=\int d(\theta,c)^2\,d\mu_f(\theta)$.

**Theorem.** For a unit vector $f$ the following are equivalent:

1. $\min_c\Phi_f(c)=\pi^2/3$;
2. $\mu_f$ is the uniform probability measure $d\theta/(2\pi)$ on $\mathbb T$;
3. the indexed family $(U^jf)_{j\in\mathbb Z}$ is orthonormal: $\langle U^jf,U^lf\rangle=\delta_{jl}$.

If $\sigma(U)$ is the whole unit circle, there are unit vectors $f_N$ with $\min_c\Phi_{f_N}(c)\to\pi^2/3$, so $\sup_{\|f\|=1}\min_c\Phi_f(c)=\pi^2/3$. The supremum need not be attained: for a dense sequence $(\theta_n)_{n\ge1}$ in $\mathbb T$ and $\nu=\sum_{n\ge1}2^{-n}\delta_{\theta_n}$, multiplication by $e^{-i\theta}$ on $L^2(\mathbb T,\nu)$ is a unitary with spectrum the whole circle, and every $\mu_f$ is purely atomic, so no unit vector satisfies these conditions.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [Hilbert direct sum of representations](../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum.md): $E_U$ exists on an arbitrary $H$, as the direct sum of the projection-valued measures on a maximal orthogonal family of cyclic subspaces $\overline{\operatorname{span}}\{U^jg:j\in\mathbb Z\}$, each separable and reducing $U$.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md), for the example.

## Proof depends on

- [The Fourier coefficients of a probability measure on the circle are bounded by its deficit of least mean squared circular distance below $\pi^2/3$](fourier-coefficients-bounded-by-the-circular-variance-deficit.md), for the vanishing of the Fourier coefficients when $\min\Phi_f=\pi^2/3$.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) and [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md), for uniqueness of a probability measure on $\mathbb T$ with given Fourier coefficients and for weak convergence.
- [Continuous integral representation of CFC coefficients](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/normal-operator-coefficient-measures/normal-cfccoefficient-measure-represents.md), for $\langle U^jf,U^lf\rangle=\int e^{-i(l-j)\theta}\,d\mu_f(\theta)$.
- [Averaging the mean squared circular distance of a probability measure on the circle over all centers gives $\pi^2/3$](average-circular-variance-over-centers.md), for $\Phi(c)=\pi^2/3$ under the uniform law and $\min\Phi_f\le\pi^2/3$.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for nonzero spectral projections of arcs when $\sigma(U)$ is the whole circle.
- [Probability measures on the circle approach least mean squared circular distance $\pi^2/3$ exactly when they converge weakly to the uniform measure](sequences-approaching-the-largest-least-angle-variance.md), for the convergence of $\min\Phi_{f_N}$ along weakly converging angle laws.
- [Spectrum of an L² multiplication operator with measurable multiplier](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md), for the spectrum of the multiplication operator in the example.

## Expansion

- Formalize the theorem, the approximation and the example.

## Sources

- Derived here.
