# Zakharov–Kolmogorov four-wave dual-cascade spectra

For a scale-invariant isotropic four-wave kinetic equation with homogeneous dispersion degree $\alpha > 0$ and quartic kernel degree $\gamma$, the Zakharov transformation yields two exact stationary cascade exponents corresponding to constant energy flux and constant wave-action flux.

**Theorem.** Let $d \ge 2$, $\omega(k) = c|k|^\alpha$ with $c > 0$ and $\alpha > 0$, and let $T^{k k_1}_{k_2 k_3}$ be a rotationally invariant four-wave interaction kernel homogeneous of degree $\gamma \in \mathbb{R}$. Define the two critical exponents

$$
\nu_E := d + \frac{2\gamma}{3}, \qquad \nu_Q := d + \frac{2\gamma - \alpha}{3}.
$$

1. **Direct energy-cascade KZ spectrum:** Whenever the locality condition holds at $\nu_E$ (absolute convergence of $\mathrm{St}_4[|k|^{-\nu}]$ in an open interval around $\nu_E$), the Zakharov exponent obeys $x_4(\nu_E) = 1$, making $1 + \omega_1/\omega_k - \omega_2/\omega_k - \omega_3/\omega_k = 0$ on $\mathcal{R}_4(\omega)$ and yielding the stationary energy-cascade solution $n(k) = C_E P^{1/3} |k|^{-\nu_E}$ with constant energy flux $P$.
2. **Inverse wave-action-cascade KZ spectrum:** Whenever locality holds at $\nu_Q$, the Zakharov exponent obeys $x_4(\nu_Q) = 0$, making $1 + 1 - 1 - 1 = 0$ and yielding the stationary wave-action-cascade solution $n(k) = C_Q Q^{1/3} |k|^{-\nu_Q}$ with constant wave-action flux $Q$.
3. **Canonical realizations:**
   - For two-dimensional deep-water gravity waves ($d = 2$, $\alpha = 1/2$, $\gamma = 3$), both cascades are local and give $n_E(k) \propto |k|^{-4}$ ($E(k) \propto |k|^{-5/2}$, $E(\omega) \propto \omega^{-4}$) and $n_Q(k) \propto |k|^{-23/6}$ ($E(k) \propto |k|^{-7/3}$, $E(\omega) \propto \omega^{-11/3}$).
   - For the three-dimensional defocusing or focusing cubic nonlinear Schrödinger equation ($d = 3$, $\alpha = 2$, $\gamma = 0$), the exponents are $\nu_E = 3$ (energy cascade, with a known logarithmic correction at the locality boundary) and $\nu_Q = 7/3$ (local inverse wave-action cascade).

## Depends on

- [Zakharov conformal transformation of scale-invariant collision integrals](zakharov-transformation-for-scale-invariant-collision-integrals.md)
- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Proof depends on

- [Zakharov conformal transformation of scale-invariant collision integrals](zakharov-transformation-for-scale-invariant-collision-integrals.md)
- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Sources

- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer-Verlag (1992), Section 3.1.3 and Section 3.2, pp. 90–108, [DOI:10.1007/978-3-642-50052-7](https://doi.org/10.1007/978-3-642-50052-7).
- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 9, Sections 9.2–9.4, pp. 147–161, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
