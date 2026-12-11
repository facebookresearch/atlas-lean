# Quadratic phase profile for large free evolution times

Let $H_0=-\Delta$ be the self-adjoint free Schrödinger operator on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, with domain $H^2(\mathbb R^n)$. For $\psi\in L^2$, write $\psi_t=e^{-itH_0}\psi$; no membership of $\psi$ in the operator domain is required. Use the unitary angular-frequency transform, given on $L^1\cap L^2$ by $\widehat\psi(p)=(2\pi)^{-n/2}\int e^{-ip\cdot y}\psi(y)\,dy$ and extended in $L^2$. For every $\psi\in L^2$ and $t\ne0$, define the comparison profile in spatial coordinates by

$$V_t(x)=(2it)^{-n/2} e^{i|x|^2/(4t)}\widehat\psi\!\left(\frac{x}{2t}\right),\qquad (2it)^{-n/2}=|2t|^{-n/2}e^{-i\,\operatorname{sgn}(t)n\pi/4}.$$

Then $\|\psi_t-V_t\|_{L^2(\mathbb R^n)}\to0$ as $|t|\to\infty$. The convergence concerns the spatial norm, not individual point values of an arbitrary square-integrable wave.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): for the angular convention take the graph transform at $p/(2\pi)$ and multiply by $(2\pi)^{-n/2}$. The frequency change of variables makes this an $L^2$ isometry.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): both spatial and momentum integrals use Lebesgue measure.

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../free-schrodinger-propagator-dispersive-decay.md): expand $|x-y|^2$ in the integral kernel. After factoring out the phase at $x$, the remaining integral is the angular-frequency Fourier transform of $e^{i|y|^2/(4t)}\psi(y)$ evaluated at $x/(2t)$, with coefficient $(2it)^{-n/2}$. Start with Schwartz data.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): with $p=2$ and complex values, use compactly supported smooth data, which are Schwartz. For fixed nonzero $t$ both sides of the exact factorization are bounded on $L^2$: the propagator, phase multipliers, normalized dilation and Fourier transform are isometries. Hence the identity extends to all $L^2$ data.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the dilation $p=x/(2t)$ has absolute Jacobian $|2t|^{-n}$; the modulus of the coefficient therefore makes the comparison dilation an isometry for either sign of time.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): after the isometries, the squared error is the integral of $|e^{i|y|^2/(4t)}-1|^2|\psi(y)|^2$. The integrand tends to zero pointwise and is bounded by $4|\psi(y)|^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=212), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.4, kernel (7.41) on p. 199, factorization (7.43) and Lemma 7.20, (7.44), p. 200. See also §7.3, (7.28)–(7.32), pp. 197–198, for the units and the Hamiltonian domain. For the angular transform and its extension from Schwartz data, see §7.1, (7.3), p. 187, and [Theorem 7.5 and Lemma 7.6, p. 190](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202).
