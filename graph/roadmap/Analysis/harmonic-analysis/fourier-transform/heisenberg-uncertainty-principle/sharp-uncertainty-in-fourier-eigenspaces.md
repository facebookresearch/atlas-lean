# Sharp uncertainty bounds in each of the four Fourier eigenspaces

Use the unitary angular-frequency Fourier transform on $L^2(\mathbb R;\mathbb C)$, with phase $e^{-ix\xi}$ and integral prefactor $(2\pi)^{-1/2}$: the continuous linear extension to $L^2(\mathbb R;\mathbb C)$ of $\widehat\varphi(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}\varphi(x)e^{-ix\xi}\,dx$ from Schwartz functions $\varphi$. Let $h_0(x)=\pi^{-1/4}e^{-x^2/2}$ and $h_n=(x-d/dx)^n h_0/\sqrt{2^n n!}$ be the normalized Hermite functions. Fix $j\in\{0,1,2,3\}$ and a unit vector $f\in L^2(\mathbb R;\mathbb C)$ satisfying $\widehat f=(-i)^j f$. Write $a_n=\langle h_n,f\rangle$, with the inner product linear in the second variable. Position and frequency have the probability densities $|f|^2$ and $|\widehat f|^2$ on $\mathbb R$. For a probability density $\rho$ with $\int x^2\rho(x)\,dx<\infty$, its mean is $\mu=\int x\rho(x)\,dx$ and its variance is $\int(x-\mu)^2\rho(x)\,dx$. The position second moment of $f$, possibly infinite, is exactly

$$
 \int_{\mathbb R}x^2|f(x)|^2\,dx=\sum_{k\ge0}(j+4k+\tfrac12)|a_{j+4k}|^2.
$$

If it is finite, position and frequency both have mean zero and the same variance $V$. The product of their standard deviations is therefore $V$, and

$$
 V\ \ge\ j+\tfrac12+4\big(1-|\langle h_j,f\rangle|^2\big).
$$

In particular the minimum uncertainty product in the four eigenspaces, in order $1,-i,-1,i$, is respectively $1/2,3/2,5/2,7/2$; in each case only the lowest allowed Hermite mode up to constant phase attains it. The coefficient $4$ in the stronger inequality is best possible for every $j$. Equality in that inequality holds exactly on the unit sphere of $\operatorname{span}\{h_j,h_{j+4}\}$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Normalized Hermite functions by successive creation](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/normalized-states-by-successive-creation.md)
- [Fourier transform in angular frequency](../../wavelets/wavelet-scattering-transform/angular-fourier.md)
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Orthonormality of harmonic oscillator eigenstates](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier phase of the normalized Hermite functions](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/fourier-phase-of-normalized-hermite-functions.md)
- [Density of polynomial multiples of a Gaussian in Euclidean space](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/density-of-polynomial-gaussians-in-euclidean-space.md)

## Expansion

A good expansion links:

- The three-term recurrence $x\,h_n=\big(\sqrt{n+1}\,h_{n+1}+\sqrt n\,h_{n-1}\big)/\sqrt2$ for the normalized Hermite functions (no page yet).
- The parity $h_n(-x)=(-1)^nh_n(x)$ of the normalized Hermite functions (no page yet).
- The Fourier transform of $f$ in terms of its Hermite coefficients, $\widehat f=\sum_n(-i)^n\langle h_n,f\rangle h_n$ (no page yet).
- The position second moment $\int x^2|f|^2$ of $f\in L^2(\mathbb R;\mathbb C)$ in terms of its Hermite coefficients, finite or infinite (no page yet).
- [Orthonormality of harmonic oscillator eigenstates](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)
- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md)
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=225), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.3, (8.37)–(8.43), printed p. 213, for the definition of the normalized Hermite functions through the creation operator.

- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §3, pp. 215–216. Their identity (3.9), attributed to de Bruijn, yields the moment identity after the Fourier normalization is changed: on a Fourier eigenspace the two squared moments agree. The centred Heisenberg inequality gives the $j=0$ minimum, and the odd-function inequality and its equality case give the $j=1$ minimum and minimizers.

The minima for $j=2,3$, the stability inequality, its sharp constant $4$ and its equality set are derived here.
