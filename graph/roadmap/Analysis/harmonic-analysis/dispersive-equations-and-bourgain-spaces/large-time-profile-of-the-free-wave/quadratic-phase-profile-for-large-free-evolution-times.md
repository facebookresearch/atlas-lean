# Quadratic phase profile for large free evolution times

Let $H_0=-\Delta$ on $L^2(\mathbb R^n;\mathbb C)$, $n\ge1$, and let $\psi_t=e^{-itH_0}\psi$. Use the unitary angular-frequency transform, given on $L^1\cap L^2$ by $\widehat\psi(p)=(2\pi)^{-n/2}\int e^{-ip\cdot y}\psi(y)\,dy$ and extended in $L^2$. For every $\psi\in L^2$ and $t\ne0$, define the comparison profile in spatial coordinates by

$$V_t(x)=(2it)^{-n/2} e^{i|x|^2/(4t)}\widehat\psi\!\left(\frac{x}{2t}\right),\qquad (2it)^{-n/2}=|2t|^{-n/2}e^{-i\,\operatorname{sgn}(t)n\pi/4}.$$

Then $\|\psi_t-V_t\|_{L^2(\mathbb R^n)}\to0$ as $|t|\to\infty$. The convergence concerns the spatial norm, not individual point values of an arbitrary square-integrable wave.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier transform on the Schwartz space](../../fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../free-schrodinger-propagator-dispersive-decay.md): expand $|x-y|^2$ in the integral kernel. After factoring out the phase at $x$, the remaining integral is the angular-frequency Fourier transform of $e^{i|y|^2/(4t)}\psi(y)$ evaluated at $x/(2t)$, with coefficient $(2it)^{-n/2}$. Start with Schwartz data.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): the graph Fourier isometry uses $e^{-2\pi i y\cdot\xi}$; in angular variables $p=2\pi\xi$, multiply its value at $p/(2\pi)$ by $(2\pi)^{-n/2}$. This gives a unitary transform, so the identity extends by density and the Fourier step preserves the error norm.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the dilation $p=x/(2t)$ has absolute Jacobian $|2t|^{-n}$; the modulus of the coefficient therefore makes the comparison dilation an isometry for either sign of time.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): after the isometries, the squared error is the integral of $|e^{i|y|^2/(4t)}-1|^2|\psi(y)|^2$. The integrand tends to zero pointwise and is bounded by $4|\psi(y)|^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=212), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.4, kernel (7.41) on p. 199, factorization (7.43) and Lemma 7.20, (7.44), p. 200; §7.1, (7.3), p. 187, for the frequency convention.
