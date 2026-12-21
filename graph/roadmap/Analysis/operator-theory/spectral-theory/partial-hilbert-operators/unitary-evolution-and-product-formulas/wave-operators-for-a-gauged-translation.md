# Wave operators for the translation generator with a real potential

On complex $L^2(\mathbb R)$ let $D=-i\,d/dx$ and $H=D+V$ on $H^1(\mathbb R)$, with $V$ a real bounded measurable multiplication potential. Write $F(x)=\int_0^x V(s)\,ds$. For either sign, the wave operator

$$
\Omega_\pm=\operatorname{s-lim}_{t\to\pm\infty} e^{itH} e^{-itD}
$$

exists on all of $L^2$ if and only if the ordinary improper limit $F_\pm=\lim_{x\to\pm\infty}F(x)$ is finite. When it exists it is multiplication by $e^{i(F_\pm-F(x))}$ and is unitary. If both exist, the scattering operator $\Omega_+^*\Omega_-$ is the scalar $e^{i(F_--F_+)}I$. Absolute convergence of the improper integrals is not required. In either direction the convergence is in operator norm only if $V=0$ almost everywhere.

## Depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): the self-adjoint generators give the two unitary groups in the comparison. Their exponentials are taken in the spectral calculus.
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the common domain consists of square-integrable functions on the line whose first weak derivative is square-integrable.
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md): the convention is $e^{-itD}$ for the free evolution. Strong convergence means convergence on every fixed input vector.
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): a unimodular multiplier and its conjugate give mutually inverse isometries on $L^2$.

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): the translation group.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the inequality on $L^2(0,1)$.
- [Norm of an L² multiplication operator with measurable multiplier](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): the operator norm of a multiplication operator.

## Expansion

A good expansion links:

- The free group is translation: $(e^{-itD}f)(x)=f(x-t)$ for $f\in L^2(\mathbb R)$ and real $t$ (Teschl, §8.1, (8.3)–(8.4), pp. 207–208).
- Absolutely continuous description of $H^1(\mathbb R)$: $f\in H^1$ exactly when $f$ has a locally absolutely continuous representative with almost-everywhere derivative in $L^2$.
- Gauge transformation: with $G$ multiplication by $e^{-iF}$, $G$ maps $H^1$ onto $H^1$ and $D+V=GDG^*$ there.
- Functional calculus under unitary equivalence: for self-adjoint $A$, unitary $U$ and bounded Borel $\phi$, $UAU^*$ is self-adjoint and $\phi(UAU^*)=U\phi(A)U^*$.
- The Lebesgue differentiation theorem, giving $F'=V$ almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=295), AMS Graduate Studies in Mathematics 157 (2014), §12.1, (12.1)–(12.4), pp. 283–284, and (12.9), p. 284, for wave and scattering operators; §8.1, (8.3)–(8.4), pp. 207–208, for the momentum sign in the translation group.

- S. Richard, *Operator theory on Hilbert spaces*, Nagoya, Spring Semester 2026 (28 June 2026), Example 5.1.3, pp. 64–65, for the free translation group, and Definition 5.2.1, (5.7), p. 68, for the order of the two evolution operators. For a real integrable potential, Example 5.2.8, p. 72, uses multiplication by $e^{-iF(x)}$ to conjugate the free generator and gives the wave multipliers $e^{i(F_\pm-F(x))}$. In this integrable case the scalar $e^{i(F_--F_+)}$ follows from these multipliers and Definition 5.3.1, p. 73; it is not a separate formula stated in the example.

For bounded real potentials, the extension to conditionally convergent improper integrals, the necessity of a finite one-sided limit for strong convergence, and the obstruction to operator-norm convergence for a nonzero potential are the conclusions established here. The main result is derived here.
