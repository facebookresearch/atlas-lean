# Large-time position probability from initial momentum

Let $H_0=-\Delta$ be the self-adjoint free Schrödinger operator on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, with domain $H^2(\mathbb R^n)$. For $\psi\in L^2$, write $\psi_t=e^{-itH_0}\psi$; no membership of $\psi$ in the operator domain is required. Use the unitary angular-frequency transform, given on $L^1\cap L^2$ by $\widehat\psi(p)=(2\pi)^{-n/2}\int e^{-ip\cdot y}\psi(y)\,dy$ and extended in $L^2$. Suppose $\|\psi\|_2=1$, and let $\Omega\subset\mathbb R^n$ be a Borel region. Its position probability and the initial momentum probability of the rescaled region satisfy

$$\int_\Omega |\psi_t(x)|^2\,dx-\int_{(2t)^{-1}\Omega}|\widehat\psi(p)|^2\,dp\longrightarrow 0\qquad(|t|\to\infty).$$

Here $(2t)^{-1}\Omega=\{x/(2t):x\in\Omega\}$. In particular the rescaling reverses direction for negative time. This is an asymptotic difference of probabilities, not an exact identity of densities at finite time.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): for the angular convention take the graph transform at $p/(2\pi)$ and multiply by $(2\pi)^{-n/2}$. The frequency change of variables makes this an $L^2$ isometry.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): use the free unitary evolution, not the $L^1$ dispersive bound.
- [Probability density of a wavefunction](../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/density.md): for a normalized state integrate the squared modulus of its position or momentum wavefunction over the indicated region.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): both spatial and momentum integrals use Lebesgue measure.

## Proof depends on

- [Large-time $L^2$ profile of free evolution](large-time-fourier-profile-of-free-evolution.md): supplies the rescaled comparison wave and its norm estimate.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): let $V_t$ denote the comparison wave in (7.44). Since $\big||u|-|v|\big|\le|u-v|$, the error in the regional probability is at most $(\|\psi_t\|_2+\|V_t\|_2)\|\psi_t-V_t\|_2$. The first factor is two by unitarity, Plancherel and the normalized dilation.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the quadratic phase disappears on taking the modulus. The absolute Jacobian turns the integral of $|V_t|^2$ over $\Omega$ into the momentum integral over $(2t)^{-1}\Omega$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=212), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.4, the regional probability statement (Dollard’s theorem) in the paragraph after Lemma 7.20, (7.44), p. 200. The units are specified in §7.3, p. 197, and the evolution multiplier is (7.38), p. 199. The squared-modulus norm estimate above independently justifies the passage from the lemma to regional probabilities. See also §7.3, (7.28)–(7.32), pp. 197–198, for the units and the Hamiltonian domain. For the angular transform and its extension from Schwartz data, see §7.1, (7.3), p. 187, and [Theorem 7.5 and Lemma 7.6, p. 190](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202).
