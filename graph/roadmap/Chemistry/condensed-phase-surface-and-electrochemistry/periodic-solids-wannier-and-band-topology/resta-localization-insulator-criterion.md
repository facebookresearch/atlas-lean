# Resta–Sorella Many-Body Localization Criterion for Insulators

The ground-state expectation of the periodic position operator defines a localization length that stays finite for band insulators, where it equals the gauge-invariant Wannier spread per electron, and is infinite for the free-electron metal.

Let $a > 0$, let $M \ge 1$ be the number of unit cells and let $L = Ma$. For an $N$-electron state $\Psi$ on the ring $\mathbb{R}/L\mathbb{Z}$, with total position $X = \sum_{j=1}^{N} x_j$, define

$$
z_N = \langle \Psi \vert e^{2\pi i X/L} \vert \Psi \rangle, \qquad \lambda^2 = -\frac{L^2}{4\pi^2 N}\ln\lvert z_N \rvert^2 \in [0, \infty],
$$

with $\lambda = \infty$ when $z_N = 0$. The operator $e^{2\pi i X/L}$ is well defined on the ring because $e^{2\pi i x/L}$ is $L$-periodic.

1. (Band insulators.) Let $V$ be a real bounded $a$-periodic potential and let $h = -\frac{d^2}{dx^2} + V$ have its lowest $n_{\mathrm{occ}} \ge 1$ bands separated from the rest of the spectrum by a gap. For each $M$ let $\Psi_M$ be the Slater determinant of the $N = n_{\mathrm{occ}}M$ Bloch states of these bands at the quasi-momenta $k \in \frac{2\pi}{L}\mathbb{Z} \cap [-\pi/a, \pi/a)$ (spinless electrons). Let $P(k)$ be the projection onto the span of the cell-periodic parts of the occupied Bloch functions at $k$. Then $z_N \ne 0$ for all large $M$, and

    $$
    \lim_{M \to \infty} \lambda^2 = \frac{\Omega_I}{n_{\mathrm{occ}}}, \qquad \Omega_I = \frac{a}{2\pi}\int_{-\pi/a}^{\pi/a} \operatorname{Tr}\big(\partial_k P(k)\,(1 - P(k))\,\partial_k P(k)\big)\, dk,
    $$

    where $\Omega_I$ is the gauge-invariant (Marzari–Vanderbilt) part of the Wannier spread of the occupied bands, a finite number.

2. (Free-electron metal.) If $\Psi$ is the Slater determinant of the $N$ plane waves $e^{ikx}/\sqrt{L}$ with $k$ ranging over any $N$ consecutive elements of $\frac{2\pi}{L}\mathbb{Z}$, then $z_N = 0$ and $\lambda = \infty$ for every $L$.

## Context

Kohn characterized insulators by the localization of the many-electron ground state rather than by band gaps; the Resta–Sorella quantity makes this precise and computable in correlated calculations, including quantum Monte Carlo. Souza, Wilkens and Martin related the same localization length to the integrated longitudinal optical conductivity, linking it to measurable spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a Slater determinant of orthonormal orbitals $\phi_1,\dots,\phi_N$, $z_N = \det\big(\langle\phi_i\vert e^{2\pi i x/L}\vert\phi_j\rangle\big)$, and multiplication by $e^{2\pi i x/L}$ maps the Bloch state at $k$ to quasi-momentum $k + 2\pi/L$. Hence $z_N$ factorizes as a product over the mesh of determinants of overlap matrices $S(k, k + \Delta k)_{mn} = \langle u_{mk}\vert u_{n,k+\Delta k}\rangle$ with $\Delta k = 2\pi/L$, closed by the periodic gauge. Expanding $\lvert\det S(k,k+\Delta k)\rvert^2 = 1 - \Delta k^2\operatorname{Tr}(\partial_k P(1-P)\partial_k P) + O(\Delta k^3)$ uniformly in $k$, summing the logarithms over the $M$ mesh points and using $N = n_{\mathrm{occ}}M$ gives the Riemann-sum limit $\Omega_I/n_{\mathrm{occ}}$. For the metal, $e^{2\pi i X/L}$ shifts the set of occupied momenta by one quantum, producing a determinant orthogonal to the original one. Prerequisites include the Cauchy–Binet/overlap determinant formula for Slater determinants, smoothness of $P(k)$ for gapped bands, uniform second-order expansion of overlap determinants, and Riemann-sum convergence.

## Sources

- [R. Resta, S. Sorella, Electron localization in the insulating state, Phys. Rev. Lett. 82 (1999) 370–373](https://doi.org/10.1103/PhysRevLett.82.370)
- [I. Souza, T. Wilkens, R. M. Martin, Polarization and localization in insulators: generating function approach, Phys. Rev. B 62 (2000) 1666–1683](https://doi.org/10.1103/PhysRevB.62.1666)
