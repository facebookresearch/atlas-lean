# Hasselmann's four-wave kinetic equation

Hasselmann (1962) and Zakharov, L'vov and Falkovich (1992) state that in the weakly nonlinear, random-phase limit, the wave-action spectrum of deep-water surface gravity waves evolves by a four-wave resonant collision integral that conserves action, energy, and momentum, increases entropy, and admits stationary Kolmogorov–Zakharov power-law spectra.

Let $n(\mathbf{k}, t) > 0$ be the wave-action spectral density of a statistically homogeneous field of deep-water surface gravity waves with wavevector $\mathbf{k} \in \mathbb{R}^2$ and linear frequency $\omega(\mathbf{k}) = \sqrt{g|\mathbf{k}|}$. Write $n_j = n(\mathbf{k}_j)$, $\omega_j = \omega(\mathbf{k}_j)$, and let $T_{0123} = T(\mathbf{k}_0, \mathbf{k}_1, \mathbf{k}_2, \mathbf{k}_3)$ be the real four-wave interaction coefficient of the Zakharov Hamiltonian for free-surface potential flow, symmetric under $0 \leftrightarrow 1$, $2 \leftrightarrow 3$, and $(01) \leftrightarrow (23)$ on the resonant manifold. Hasselmann (1962, Sections 2–5) and Zakharov (1968, Section 1, pp. 190–192) state the kinetic equation

$$
\partial_t n_0 = 4\pi\int |T_{0123}|^2\,\delta(\mathbf{k}_0 + \mathbf{k}_1 - \mathbf{k}_2 - \mathbf{k}_3)\,\delta(\omega_0 + \omega_1 - \omega_2 - \omega_3)\left(n_1 n_2 n_3 + n_0 n_2 n_3 - n_0 n_1 n_2 - n_0 n_1 n_3\right) d\mathbf{k}_1\,d\mathbf{k}_2\,d\mathbf{k}_3.
$$

Zakharov, L'vov and Falkovich (1992, Sections 2.1 and 3.1) and Nazarenko (2011, Chapter 6) state that for sufficiently regular and decaying solutions:

1. Total action $\int n\,d\mathbf{k}$, energy $\int \omega n\,d\mathbf{k}$, and momentum $\int \mathbf{k}\,n\,d\mathbf{k}$ are conserved.
2. The entropy production $\int (\partial_t n / n)\,d\mathbf{k}$ is nonnegative. When all integrals converge and can be symmetrised, it is $\pi$ times the integral of $|T_{0123}|^2\,n_0 n_1 n_2 n_3\,(1/n_0 + 1/n_1 - 1/n_2 - 1/n_3)^2$ over all $\mathbf{k}_0, \dots, \mathbf{k}_3$ against the two delta functions above. So it vanishes if and only if $1/n$ is a collision invariant, that is, $1/n_0 + 1/n_1 = 1/n_2 + 1/n_3$ on almost all resonant quartets with $T_{0123} \neq 0$.

They also give formal stationary spectra. These are not integrable over $\mathbb{R}^2$, so items 1 and 2 do not apply to them:

3. The Rayleigh–Jeans equilibria $n(\mathbf{k}) = \Theta / (\omega(\mathbf{k}) + \mathbf{v} \cdot \mathbf{k} + \mu)$, where this is positive. In a class of functions in which every collision invariant is a combination of $1$, $\omega$ and the components of $\mathbf{k}$, the equality condition of item 2, which makes sense for these spectra too, reads $1/n = A + B\,\omega(\mathbf{k}) + \mathbf{C} \cdot \mathbf{k}$ with constants $A, B, \mathbf{C}$. For $B \neq 0$ these are exactly the Rayleigh–Jeans equilibria; for $B = 0$ they include the constant spectra. The integrand of item 2 then vanishes on every resonant quartet, while for the spectra in item 4 the collision terms cancel only after integration.
4. The isotropic power laws $n \propto |\mathbf{k}|^{-4}$ (constant downscale energy flux, corresponding to frequency spectrum $E(\omega) \propto \omega^{-4}$) and $n \propto |\mathbf{k}|^{-23/6}$ (constant upscale action flux) are stationary Kolmogorov–Zakharov solutions wherever the collision integral converges locally.

## Expansion

Decomposition targets include: (1) deriving the quartic Zakharov Hamiltonian and four-wave interaction kernel $T_{0123}$ with its resonant-manifold symmetries (excluding the nontrivial collinear resonant quartets, where $T_{0123}$ vanishes per Dyachenko–Zakharov, but not the trivial ones $\{\mathbf{k}_2, \mathbf{k}_3\} = \{\mathbf{k}_0, \mathbf{k}_1\}$); (2) proving exact conservation of action, energy, and momentum and the $H$-theorem for entropy production; (3) verifying the stationary Kolmogorov–Zakharov power-law spectra and their local convergence via the Zakharov transformation; and (4) establishing rigorous kinetic-limit validity from the free-surface Euler equations together with regularity near degenerate resonances.

## Depends on

- [Dispersion relation from the linearized free-surface conditions](dispersion-from-surface-conditions.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](../../../Physics/free-boundary-water-waves/hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)

## Proof depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](../../../Physics/free-boundary-water-waves/hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)

## Sources

- K. Hasselmann, *On the non-linear energy transfer in a gravity-wave spectrum. Part 1. General theory*, J. Fluid Mech. 12(4) (1962), 481–500, [DOI:10.1017/s0022112062000373](https://doi.org/10.1017/s0022112062000373), Sections 2–5 (not read; unverified).
- V. E. Zakharov, *Stability of periodic waves of finite amplitude on the surface of a deep fluid*, J. Appl. Mech. Tech. Phys. 9(2) (1968), 190–194, [DOI:10.1007/bf00913182](https://doi.org/10.1007/bf00913182), Section 1, pp. 190–192 (not read; unverified).
- V. E. Zakharov, V. S. L'vov, and G. Falkovich, *Kolmogorov Spectra of Turbulence I: Wave Turbulence*, Springer (1992), Sections 2.1 and 3.1 (not read; unverified).
- S. Nazarenko, *Wave Turbulence*, Springer (2011), Chapter 6 (not read; unverified).
