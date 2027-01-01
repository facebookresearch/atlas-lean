# Erased-block sample energy and the complementary-arc concentration matrix

Fix integers $a$ and $n\ge0$, let $J=\{a,a+1,\dots,a+n\}$ and $0<\delta<\pi$, and put $I_\delta=[-\pi+\delta,\pi-\delta]$. For $G\in L^2(I_\delta)$ let $f(t)=(2\pi)^{-1}\int_{I_\delta}G(\theta)e^{it\theta}\,d\theta$. Let $M$ and $T_\delta$ be the $(n+1)\times(n+1)$ Hermitian matrices

$$
M_{jk}=\frac1{2\pi}\int_{I_\delta}e^{i(j-k)\theta}\,d\theta,\qquad (T_\delta)_{jk}=\frac1{2\pi}\int_{-\delta}^{\delta}e^{i(j-k)\theta}\,d\theta\qquad(0\le j,k\le n),
$$

and $D=\operatorname{diag}((-1)^j)_{j=0}^n$. Then $\sum_{k\in\mathbb Z}|f(k)|^2=(2\pi)^{-1}\int_{I_\delta}|G|^2$, $I-M=DT_\delta D$, and

$$
\sup_{G\ne0}\frac{\sum_{k\in J}|f(k)|^2}{\sum_{k\in\mathbb Z}|f(k)|^2}=\lambda_{\max}(M),\qquad \inf_{G\ne0}\frac{\sum_{k\notin J}|f(k)|^2}{\sum_{k\in\mathbb Z}|f(k)|^2}=\lambda_{\min}(T_\delta),
$$

both extrema being attained.

## Depends on

- [Band Limited Signal](band-limited-signal.md): band-limited signals, the inverse Fourier integral over a band.
- [Sample Signal](sample-signal.md): the samples $f(k)$ of a signal at the integers.

## Proof depends on

- [Sampling theorem for square-integrable band-limited functions](sampling-theorem-for-square-integrable-band-limited-functions.md): the squared norm of the spectrum equals the sum of the squared samples, for unit sampling within the band.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): a closed subspace is the range of an orthogonal projection, and the space is the orthogonal sum of the range and the kernel.
- A finite-dimensional subspace of a normed space is closed (Mathlib, `Submodule.isClosed_of_finiteDimensional`).
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): a Hermitian matrix has an orthonormal basis of eigenvectors with real eigenvalues.
- [Orthonormality of the circle characters](../../fourier-series/fourier-basis-of-the-circle/orthonormal.md): the characters $e^{im\theta}$ are orthonormal on the circle of length $2\pi$ with normalized measure.
- The integral of a periodic function over a period is invariant under translation (Mathlib, `Function.Periodic.intervalIntegral_add_eq`).
- Interval integrals under an affine substitution $\theta=c\,\xi+b$, $c\ne0$ (Mathlib, `intervalIntegral.integral_comp_mul_add`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
