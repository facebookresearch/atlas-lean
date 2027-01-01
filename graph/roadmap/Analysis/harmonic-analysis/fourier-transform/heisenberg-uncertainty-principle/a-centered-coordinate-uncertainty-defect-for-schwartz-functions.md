# A centered coordinate uncertainty defect for Schwartz functions

Fix $1\le j\le n$, $a,b\in\mathbb R$, and a nonzero complex Schwartz function $f$ on $\mathbb R^n$. Write $s=x_j$. Use Lebesgue measure and the unitary angular-frequency Fourier transform

$$
\widehat f(p)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ip\cdot x}f(x)\,dx.
$$

Set $X=(s-a)f$ and $Y=\partial_s f-ibf$. Then $\|X\|_2>0$ and $\|Y\|_2=\|(p_j-b)\widehat f\|_2$. For the single real coefficient $c=\|f\|_2^2/(2\|X\|_2^2)>0$ computed on all of $\mathbb R^n$,

$$
\|Y+cX\|_2^2=\|Y\|_2^2-\frac{\|f\|_2^4}{4\|X\|_2^2}.
$$

Thus $\|X\|_2\,\|(p_j-b)\widehat f\|_2\ge\tfrac12\|f\|_2^2$, with equality if and only if $Y=-cX$ in $L^2(\mathbb R^n)$.

## Depends on

- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the transform uses angular frequency $p$.

## Proof depends on

- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md): apply the real identity to the translated real and imaginary parts on each coordinate line.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the product of $X$ with the conjugate of $Y$ is integrable since both functions lie in $L^2$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): rapid decay permits integration over the transverse variables before choosing the coefficient $c$.
- [Fourier transform of mixed partial derivatives of a Schwartz function](../../continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md): the multiplier for $\partial_s$ is $ip_j$.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): in the convention with phase $e^{-2\pi i x\cdot\xi}$, substitute $p=2\pi\xi$. The Jacobian cancels the squared prefactor $(2\pi)^{-n}$.

## Sources

The defect identity and the equality test are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), AMS Graduate Studies in Mathematics 157 (2014), §7.1: the Fourier conventions (7.3)–(7.4), pp. 187–188, and the inequality, Theorem 7.11, (7.18), printed p. 193 (not read; unverified).
