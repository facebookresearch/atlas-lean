# Time-integrated transition probabilities and square-integrable spectral densities

Let $A$ be self-adjoint on a separable complex Hilbert space, with spectral measure $E$. For unit vectors $v,w$ and the inner product linear in its second argument, put $\mu(B)=\langle v,E(B)w\rangle$ and $a(t)=\langle v,e^{-itA}w\rangle$. The whole-time integral $\int_{\mathbb R}|a(t)|^2\,dt$ is finite if and only if $d\mu(E')=f(E')\,dE'$ for a Lebesgue-square-integrable density $f$. In that case

$$
 \int_{\mathbb R}|a(t)|^2\,dt=2\pi\int_{\mathbb R}|f(E')|^2\,dE'.
$$

For survival ($v=w$), suppose the spectral measure of this state is supported on an interval $I$ of length $0<W<\infty$. Then, allowing an infinite left side,

$$
 \int_0^\infty |\langle w,e^{-itA}w\rangle|^2\,dt\ \ge\ \frac{\pi}{W}.
$$

Equality holds exactly when the spectral measure of $w$ is the uniform probability measure on $I$. The interval restriction is on this state, not on the whole operator spectrum.

## Depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): the spectral exponential acts on all vectors for each real $t$. Neither vector needs to lie in the operator domain.
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md): $\mu$ is a finite complex measure: on disjoint sets the sum of the absolute coefficients is bounded by Cauchy–Schwarz applied to the norms of the orthogonal components of $v$ and $w$. For $v=w$ it is a positive probability measure.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): taking the coefficient of the spectral exponential gives $a(t)=\int e^{-its}\,d\mu(s)$. In the cycles-per-unit Fourier convention this reads $a(2\pi\xi)=\widehat\mu(\xi)$.
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): if $\mu=f\,ds$ with $f\in L^2$, then $f\in L^1$ too by finiteness of the total variation. By [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), choose smooth compactly supported $g_j\to f$ in $L^2$. Take a smooth cutoff $0\le\chi_R\le1$ equal to one on $[-R,R]$ and supported on $[-R-1,R+1]$. For fixed $R$, $\chi_Rg_j\to\chi_R f$ in both norms: the $L^1$ error is at most $\sqrt{2R+2}\,\|g_j-f\|_2$. Since $\chi_R f\to f$ in both norms, a diagonal sequence approximates $f$ in both. Its transforms therefore converge uniformly to the integral transform and in $L^2$ to the Plancherel transform; an almost-everywhere convergent subsequence identifies the two. The norm identity followed by $t=2\pi\xi$ now gives the displayed whole-line formula.
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): conversely suppose $a\in L^2(\mathbb R)$. For $\phi\in C_c^\infty(\mathbb R)$, Fourier inversion and Fubini give $\int\phi\,d\mu=\int\widehat\phi(\xi)a(-2\pi\xi)\,d\xi$. Indeed $\widehat\phi$ is integrable (two integrations by parts give quadratic decay), and $\mu$ has finite variation. Cauchy–Schwarz and Plancherel bound this by $\|\phi\|_2\|a\|_2/\sqrt{2\pi}$ in absolute value.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md): the test functions are dense in $L^2$, so the bounded functional just obtained extends and has the form $\phi\mapsto\int\phi f$ with $f\in L^2$ (conjugate the representing vector). This first identifies the measures locally: approximate the indicator of each bounded open interval by smooth functions supported there, bounded by one and converging pointwise to that indicator. Dominated convergence applies to both $|\mu|$ and $|f|\,ds$ on bounded sets. Equality on all bounded open intervals determines the locally finite measures; exhaustion then gives $\mu=f\,ds$ globally and $\int|f|=|\mu|(\mathbb R)<\infty$. For a survival amplitude, positivity gives $a(-t)=\overline{a(t)}$, so the one-sided integral is half the whole-line integral, also when infinite. In the finite case $1=\int_I f\le\sqrt W\|f\|_2$; equality holds precisely when the nonnegative density is constant almost everywhere on $I$, hence $1/W$ there and zero outside. Conversely this density gives equality. It is realized by multiplication by energy on $L^2(I,ds/W)$ with the constant unit vector.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.11)–(5.12), printed p. 150, for the transition probability and the representation of its amplitude as the Fourier transform of the coefficient spectral measure. Theorem 7.5 in §7.1, printed p. 190, gives Plancherel unitarity for functions. The finite-measure integrability criterion and the sharp one-sided bound with its equality case are deductions proved here; the time integral is not a Cesàro average.
