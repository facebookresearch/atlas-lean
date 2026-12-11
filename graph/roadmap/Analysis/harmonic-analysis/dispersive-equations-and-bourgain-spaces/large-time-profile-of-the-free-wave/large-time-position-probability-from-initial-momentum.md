# Large-time position probability from initial momentum

Let $H_0=-\Delta$ on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, and let $\psi_t=e^{-itH_0}\psi$. Use the unitary angular-frequency transform, given on $L^1\cap L^2$ by $\widehat\psi(p)=(2\pi)^{-n/2}\int e^{-ip\cdot y}\psi(y)\,dy$ and extended in $L^2$. Suppose $\|\psi\|_2=1$, and let $\Omega\subset\mathbb R^n$ be a Borel region. Its position probability and the initial momentum probability of the rescaled region satisfy

$$\int_\Omega |\psi_t(x)|^2\,dx-\int_{(2t)^{-1}\Omega}|\widehat\psi(p)|^2\,dp\longrightarrow 0\qquad(|t|\to\infty).$$

Here $(2t)^{-1}\Omega=\{x/(2t):x\in\Omega\}$. In particular the rescaling reverses direction for negative time. This is an asymptotic difference of probabilities, not an exact identity of densities at finite time.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier transform on the Schwartz space](../../fourier-transform/fourier-transform-clm.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Quadratic phase profile for large free evolution times](quadratic-phase-profile-for-large-free-evolution-times.md): use the comparison wave $V_t$ in the same spatial region. Both waves have norm one by unitarity.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): by $\big||u|-|v|\big|\le|u-v|$, the integral over the region of the absolute difference of squared moduli is at most $(\|u\|_2+\|v\|_2)\|u-v\|_2$. This tends to zero for the two waves.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the quadratic phase disappears on taking the modulus. The absolute Jacobian turns the integral of $|V_t|^2$ over $\Omega$ into the momentum integral over $(2t)^{-1}\Omega$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=212), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.4, the probability interpretation (Dollard’s theorem) immediately after Lemma 7.20, (7.44), p. 200, using the units of (7.38), p. 199. The norm estimate in the proof inputs makes the passage to probabilities explicit.
