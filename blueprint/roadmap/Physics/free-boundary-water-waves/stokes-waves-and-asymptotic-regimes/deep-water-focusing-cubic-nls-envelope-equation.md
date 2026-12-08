# Deep-water focusing cubic nonlinear Schrödinger wave-packet envelope

In infinite depth, a weakly nonlinear narrow-band gravity wave packet of steepness $\varepsilon \ll 1$ around carrier wavenumber $k_0 > 0$ has its slowly varying complex amplitude governed on the $O(\varepsilon^{-2})$ timescale by the focusing one-dimensional cubic nonlinear Schrödinger equation.

**Theorem (Zakharov).** Let $g > 0$, $k_0 > 0$, $\omega_0 = \sqrt{g k_0}$, and group speed $c_g = \omega_0 / (2 k_0)$. Consider the two-dimensional ($d = 1$) infinite-depth pure-gravity Zakharov–Craig–Sulem water-wave system with narrow-band modulated wave-packet ansatz

$$
\eta(x, t) = \varepsilon \operatorname{Re}\left( A(X, T) \, e^{\mathrm{i}(k_0 x - \omega_0 t)} \right) + \varepsilon^2 \eta_2(x, t) + O(\varepsilon^3),
$$

where $X := \varepsilon(x - c_g t)$ and $T := \varepsilon^2 t$ are the slow group-frame spatial coordinate and modulation time. Expanding the Dirichlet–Neumann operator $G(\eta) = G_0 + G_1(\eta) + G_2(\eta) + \cdots$ to cubic order $O(\varepsilon^3)$ and removing resonant secular terms at frequency $(k_0, \omega_0)$ forces the complex envelope $A(X, T)$ to satisfy the **one-dimensional focusing cubic nonlinear Schrödinger (NLS) equation**

$$
\mathrm{i}\frac{\partial A}{\partial T} - \frac{\omega_0}{8 k_0^2} \frac{\partial^2 A}{\partial X^2} - \frac{1}{2} \omega_0 k_0^2 |A|^2 A = 0.
$$

Because both the dispersive coefficient $p = -\omega_0/(8 k_0^2) < 0$ and the cubic nonlinear coefficient $q = -\frac{1}{2}\omega_0 k_0^2 < 0$ have the same sign ($p q = \omega_0^2 / 16 > 0$), the equation is of **focusing type**, reproducing the deep-water Stokes frequency shift $\omega = \omega_0(1 + \frac{1}{2} k_0^2 |\varepsilon A|^2)$ and sideband instability of constant-amplitude plane waves.

## Depends on

- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](../hamiltonian-and-well-posedness/dirichlet-neumann-shape-derivative-and-taylor-expansion.md)
- [Levi-Civita existence and Stokes expansion of small-amplitude periodic waves](levi-civita-small-amplitude-stokes-wave-existence.md)
- [Group velocity of a narrow-band wave packet](../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](../hamiltonian-and-well-posedness/dirichlet-neumann-shape-derivative-and-taylor-expansion.md)
- [Levi-Civita existence and Stokes expansion of small-amplitude periodic waves](levi-civita-small-amplitude-stokes-wave-existence.md)
- [Group velocity of a narrow-band wave packet](../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Sources

- V. E. Zakharov, *Stability of periodic waves of finite amplitude on the surface of a deep fluid*, J. Appl. Mech. Tech. Phys. 9(2) (1968), 190–194, [DOI:10.1007/bf00913182](https://doi.org/10.1007/bf00913182).
- N. Totz and S. Wu, *A rigorous justification of the modulation approximation to the 2D full water wave problem*, Commun. Math. Phys. 310(3) (2012), 817–883, Section 1, [DOI:10.1007/s00220-012-1422-2](https://doi.org/10.1007/s00220-012-1422-2).
