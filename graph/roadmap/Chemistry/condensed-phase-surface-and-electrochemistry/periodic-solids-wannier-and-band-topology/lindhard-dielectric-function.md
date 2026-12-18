# Lindhard Dielectric Function of the Homogeneous Electron Gas

The random-phase dielectric function of the three-dimensional electron gas has an explicit closed form that reduces to Thomas–Fermi screening at long wavelength, has a logarithmically singular slope at twice the Fermi wavevector, and yields the plasma frequency.

Consider spin-$\tfrac12$ noninteracting electrons of mass $m > 0$ and charge $-e$ in $\mathbb{R}^3$ (Gaussian units) at zero temperature with Fermi wavevector $k_F > 0$, density $n = k_F^3/(3\pi^2)$, dispersion $\varepsilon_{\mathbf{k}} = \hbar^2\lvert\mathbf{k}\rvert^2/2m$, occupations $f_{\mathbf{k}} = \mathbf{1}[\lvert\mathbf{k}\rvert < k_F]$ and density of states at the Fermi level $N_F = mk_F/(\pi^2\hbar^2)$. Define the Lindhard response function and the random-phase dielectric function by

$$
\chi_0(q,\omega) = 2\int_{\mathbb{R}^3}\frac{d^3k}{(2\pi)^3}\,\frac{f_{\mathbf{k}} - f_{\mathbf{k}+\mathbf{q}}}{\hbar\omega + \varepsilon_{\mathbf{k}} - \varepsilon_{\mathbf{k}+\mathbf{q}} + i0^{+}}, \qquad \epsilon(q,\omega) = 1 - \frac{4\pi e^2}{q^2}\chi_0(q,\omega),
$$

for $q = \lvert\mathbf{q}\rvert > 0$, where at $\omega = 0$ the integral is a principal value. Let $F(x) = \frac12 + \frac{1-x^2}{4x}\ln\left\lvert\frac{1+x}{1-x}\right\rvert$ for $x > 0$, $x \ne 1$, and $F(1) = \frac12$, and let $k_{TF}^2 = 4\pi e^2 N_F$.

1. (Static form.) For every $q > 0$, $\chi_0(q,0) = -N_F\,F(q/2k_F)$, hence

    $$
    \epsilon(q,0) = 1 + \frac{k_{TF}^2}{q^2}\,F\!\left(\frac{q}{2k_F}\right).
    $$

2. (Limits and singularity.) $F$ is continuous on $(0,\infty)$ with $F(x) \to 1$ as $x \to 0^{+}$, so $q^2(\epsilon(q,0) - 1) \to k_{TF}^2$ as $q \to 0^{+}$ (Thomas–Fermi screening); $F$ is smooth on $(0,1) \cup (1,\infty)$ with $F'(x) = \frac12\ln\lvert 1-x\rvert + O(1)$ as $x \to 1$, so $\epsilon(\cdot,0)$ is continuous at $q = 2k_F$ with logarithmically divergent derivative; and $F(x) = \frac{1}{3x^2} + O(x^{-4})$ as $x \to \infty$, so $\epsilon(q,0) - 1 = \frac{4k_{TF}^2k_F^2}{3q^4} + O(q^{-6})$.

3. (Plasmon.) For each fixed real $\omega \ne 0$, $\chi_0(q,\omega)$ is real for all sufficiently small $q > 0$ and $\chi_0(q,\omega) = \frac{nq^2}{m\omega^2} + O(q^4)$ as $q \to 0^{+}$. Hence $\epsilon(q,\omega) \to 1 - \omega_p^2/\omega^2$ with $\omega_p^2 = 4\pi ne^2/m$, and the long-wavelength longitudinal collective mode $\epsilon = 0$ occurs at $\omega = \omega_p$.

## Context

The Lindhard function is the reference model of electronic screening in metals and the starting point of RPA, GW and density-functional response calculations in chemistry and physics. Penn's model adapts the same construction to semiconductors with a gap, linking static dielectric constants to band structure.

## Depends on

None.

## Proof depends on

None.

## Expansion

At $\omega = 0$, substitute $\mathbf{k} \mapsto -\mathbf{k} - \mathbf{q}$ in the second occupation term to write $\chi_0(q,0) = 4\,\mathrm{PV}\!\int_{\lvert\mathbf{k}\rvert < k_F}\frac{d^3k}{(2\pi)^3}\frac{1}{\varepsilon_{\mathbf{k}} - \varepsilon_{\mathbf{k}+\mathbf{q}}}$, then integrate the angle in spherical coordinates to get a logarithm and integrate the radial variable by parts, which produces $F$. The asymptotics of $F$ are elementary series expansions of $\ln\frac{1+x}{1-x}$ near $0$ and $\infty$ and a decomposition $F = \frac12 + gL$ near $x = 1$. For the plasmon limit, expand $\chi_0(q,\omega)$ in powers of $\mathbf{q}$ at fixed $\omega$, outside the particle-hole continuum $\lvert\hbar\omega\rvert > \frac{\hbar^2}{2m}(2k_Fq + q^2)$; the leading term is the f-sum rule value $nq^2/(m\omega^2)$. Prerequisites include principal-value integrals in three dimensions, spherical-coordinate integration with logarithmic antiderivatives, and uniform Taylor expansion of the integrand away from the continuum.

## Sources

- [G. F. Giuliani, G. Vignale, Quantum Theory of the Electron Liquid, Cambridge University Press (2005), Sec. 4.4](https://doi.org/10.1017/CBO9780511619915)
- [D. R. Penn, Wave-number-dependent dielectric function of semiconductors, Phys. Rev. 128 (1962) 2093–2097](https://doi.org/10.1103/PhysRev.128.2093)
