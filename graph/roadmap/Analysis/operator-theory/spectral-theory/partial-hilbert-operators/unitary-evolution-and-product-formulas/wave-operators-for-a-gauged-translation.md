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

- [Translation, modulation, and time-frequency shift operators](../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): the free group is translation $T_t f(x)=f(x-t)$: in angular Fourier variables it multiplies by $e^{-it\xi}$, with generator the multiplier $\xi$ on $H^1$. Put $G=M_{e^{-iF}}$. The phase and its inverse are Lipschitz with bounded weak derivatives, so the product rule gives $G H^1=H^1$ and $GDG^*=D+V$. This also proves self-adjointness of $H$. Thus $e^{itH}e^{-itD}=G T_{-t} G^* T_t$ is multiplication by $e^{i(F(x+t)-F(x))}$. If the primitive converges at the chosen end, pointwise phase convergence and domination by $4|f|^2$ give the strong limit. Multiplying the two limiting phases with the indicated adjoint gives the scattering operator.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): conversely test strong convergence on $1_{[0,1]}$. After removing the fixed phase this implies that $x\mapsto e^{iF(t+x)}$ is Cauchy in $L^2(0,1)$ as $t$ tends to the chosen end. These functions have a common Lipschitz constant $M=\|V\|_\infty$. For $0<h\le1$, comparing the two endpoint values at $x=0$ with their averages on $[0,h]$ bounds their difference by $2Mh+h^{-1/2}\|e^{iF(t+\cdot)}-e^{iF(s+\cdot)}\|_{L^2(0,1)}$. First choose $h$ small, then take both times sufficiently far out. The scalar phases $e^{iF(t)}$ are therefore Cauchy and converge to a point of modulus one. On a sufficiently distant connected ray they lie in an open arc of length less than $\pi$ about that point. The continuous real primitive stays in one component of the inverse image of this arc under the exponential $r\mapsto e^{ir}$, on which the inverse argument is continuous. Hence the primitive itself has a finite limit, not merely a limit modulo $2\pi$.
- [Norm of an L² multiplication operator with measurable multiplier](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): when the strong limit exists the operator-norm error at any time $t$ is $\operatorname*{ess\,sup}_{x}|e^{iF(x+t)}-e^{iF_\pm}|$. Translation invariance makes this independent of $t$. It vanishes only if the continuous phase is constant everywhere, which forces $V=F^\prime=0$ almost everywhere. For example $V(x)=(1+x^2)^{-1}$ gives $F_\pm=\pm\pi/2$ and scattering operator $-I$ although the comparison operators do not converge in norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=295), AMS Graduate Studies in Mathematics 157 (2014), §12.1, (12.1)–(12.4), pp. 283–284, and (12.9), p. 284, for wave and scattering operators; §8.1, (8.3)–(8.4), pp. 207–208, for the momentum sign in the translation group. The one-dimensional transport model, the necessary and sufficient one-sided primitive conditions and the operator-norm obstruction are deductions here.
