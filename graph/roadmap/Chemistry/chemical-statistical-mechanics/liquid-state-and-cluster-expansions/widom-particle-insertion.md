# Widom Particle-Insertion Theorem

In the canonical ensemble the excess chemical potential of a classical fluid is exactly $-k_BT$ times the logarithm of the average Boltzmann factor of the interaction energy of a test particle inserted at a uniformly random position.

Let $\Lambda\subset\mathbb{R}^d$ be a bounded measurable set of volume $V>0$, $\beta>0$, and $N\ge0$. Let $U_N:\Lambda^N\to(-\infty,+\infty]$ and $U_{N+1}:\Lambda^{N+1}\to(-\infty,+\infty]$ be measurable, symmetric, bounded below, with the test-particle decomposition

$$
U_{N+1}(x_1,\dots,x_N,x)=U_N(x_1,\dots,x_N)+\Delta U(x;x_1,\dots,x_N),
$$

where $\Delta U$ takes values in $(-\infty,+\infty]$ (hard cores allowed). Define $Q_N=\int_{\Lambda^N}e^{-\beta U_N}\,dX$ and assume $0<Q_N<\infty$ and $Q_{N+1}<\infty$. Let $\langle\cdot\rangle_N$ be the average with respect to the probability density $e^{-\beta U_N}/Q_N$ on $\Lambda^N$, and define the excess chemical potential by

$$
e^{-\beta\mu_{\mathrm{ex}}}=\frac{Q_{N+1}}{V\,Q_N},
$$

allowing $\mu_{\mathrm{ex}}=+\infty$ when $Q_{N+1}=0$.

**Theorem.** With the convention $e^{-\infty}=0$,

$$
e^{-\beta\mu_{\mathrm{ex}}}=\Bigl\langle\frac1V\int_\Lambda e^{-\beta\Delta U(x;X)}\,dx\Bigr\rangle_N .
$$

Consequently, if $F_N=-\beta^{-1}\ln\bigl(Q_N/(N!\,\ell^{dN})\bigr)$ with thermal wavelength $\ell>0$, then $F_{N+1}-F_N=\beta^{-1}\ln\bigl((N+1)\ell^d/V\bigr)+\mu_{\mathrm{ex}}$.

## Context

The identity underlies test-particle simulation of chemical potentials, solubilities and free energies of solvation, and it is the root of the potential distribution theorem. It is exact for any interaction, including hard cores and many-body forces.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $Q_{N+1}=\int_{\Lambda^N}e^{-\beta U_N(X)}\int_\Lambda e^{-\beta\Delta U(x;X)}\,dx\,dX$ using the decomposition, which is legitimate by Tonelli's theorem since the integrand is nonnegative. Dividing by $VQ_N$ gives the stated canonical average. The free-energy difference follows by taking logarithms of $Q_{N+1}/((N+1)\ell^dQ_N)$. Prerequisites include only Tonelli for extended nonnegative functions and the convention for infinite energies; no thermodynamic limit is involved.

## Sources

- [B. Widom, Some topics in the theory of fluids, J. Chem. Phys. 39 (1963) 2808-2812](https://doi.org/10.1063/1.1734110)
