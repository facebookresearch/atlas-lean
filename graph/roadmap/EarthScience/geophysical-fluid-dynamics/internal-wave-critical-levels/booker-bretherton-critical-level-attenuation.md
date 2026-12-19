# Booker–Bretherton critical-level attenuation theorem

Booker and Bretherton (1967) state that an internal gravity wave propagating through a stably stratified shear flow with local Richardson number exceeding one quarter has its vertical momentum flux attenuated across a critical level by the factor $\exp(-2\pi\sqrt{\operatorname{Ri}_c - 1/4})$.

Consider a two-dimensional inviscid Boussinesq stratified shear flow with background velocity $U(z)$ and buoyancy frequency $N(z) > 0$, both real-analytic in a neighborhood of a simple critical level $z = z_c$ where $U(z_c) = c \in \mathbb{R}$ and $U'(z_c) \neq 0$. A steady monochromatic internal gravity wave of horizontal wavenumber $k > 0$ and vertical velocity $\operatorname{Re}(\hat{w}(z) e^{ik(x - ct)})$ satisfies the Taylor–Goldstein equation

$$
\hat{w}''(z) + \left(\frac{N(z)^2}{(U(z) - c)^2} - \frac{U''(z)}{U(z) - c} - k^2\right)\hat{w}(z) = 0,
$$

with phase-averaged vertical flux of horizontal momentum $\tau(z) = -\frac{\rho_0}{2k}\operatorname{Im}(\hat{w}^*(z)\hat{w}'(z))$, where $\rho_0 > 0$. Booker and Bretherton (1967, Section 2, eqs. (2.11)–(2.19), pp. 516–521), Eliassen and Palm (1961, Section 4) and Pedlosky (2003, Section 9.5) state that:

1. on every interval not containing a critical level ($U(z) \neq c$), $\tau(z)$ is constant (Eliassen–Palm momentum-flux invariance);
2. if the local Richardson number at the critical level satisfies $\operatorname{Ri}_c = N(z_c)^2 / U'(z_c)^2 > 1/4$ and $\mu = \sqrt{\operatorname{Ri}_c - 1/4} > 0$, then near $z = z_c$, the Frobenius exponents of the regular singular point are $\frac{1}{2} \pm i\mu$. Selecting the physical branch across $z_c$ by the causal (initial-value) prescription $c \mapsto c + i\delta$ with $\delta \to 0^+$ (giving $\arg(z - z_c) = -\pi\operatorname{sgn}(U'(z_c))$ on the side $z < z_c$, equivalently $\arg(U(z) - c) = -\pi$ where $U(z) < c$), any single Frobenius branch representing a wave carrying Eliassen–Palm vertical energy flux $(c - U)\tau$ across $z_c$ has the magnitude of its momentum flux reduced on the transmitted side by the exact factor

    $$
    \frac{|\tau_{\text{trans}}|}{|\tau_{\text{inc}}|} = e^{-2\pi\mu} = \exp\!\left(-2\pi\sqrt{\operatorname{Ri}_c - \tfrac{1}{4}}\right),
    $$

    while the wave amplitude is attenuated across the critical level by $e^{-\pi\mu}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. R. Booker and F. P. Bretherton, *The critical layer for internal gravity waves in a shear flow*, J. Fluid Mech. 27(3) (1967), 513–539, [DOI:10.1017/s0022112067000515](https://doi.org/10.1017/s0022112067000515), Section 2, eqs. (2.11)–(2.19), pp. 516–521 (not read; unverified).
- A. Eliassen and E. Palm, *On the transfer of energy in stationary mountain waves*, Geofysiske Publikasjoner 22(3) (1961), 1–23, Section 4 (not read; unverified).
- J. Pedlosky, *Waves in the Ocean and Atmosphere*, Springer (2003), [DOI:10.1007/978-3-662-05131-3](https://doi.org/10.1007/978-3-662-05131-3), Section 9.5 (not read; unverified).
