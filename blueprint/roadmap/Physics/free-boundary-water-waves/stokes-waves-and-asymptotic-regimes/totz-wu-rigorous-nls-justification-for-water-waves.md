# Totz–Wu rigorous cubic NLS justification for deep-water waves

For the two-dimensional infinite-depth gravity water-wave problem with small modulated wave-packet initial data, exact solutions exist on the full $O(\varepsilon^{-2})$ cubic modulation timescale and the Eulerian free surface stays $O(\varepsilon^{3/2})$-close in $L^\infty$ to the focusing cubic NLS wave-packet envelope.

**Theorem (Totz–Wu).** Let $g > 0$, $k_0 > 0$, $\omega_0 = \sqrt{g k_0}$, and $c_g = \omega_0 / (2 k_0)$, and let $A \in C([0, T_0]; H^s(\mathbb{R}))$ (for $s$ sufficiently large) be a smooth solution of the Eulerian deep-water focusing cubic NLS equation $\mathrm{i}\partial_T A - \frac{\omega_0}{8 k_0^2}\partial_X^2 A - \frac{1}{2}\omega_0 k_0^2 |A|^2 A = 0$ on $[0, T_0]$.

Then there exist $\varepsilon_0 > 0$ and $C > 0$ such that for every $0 < \varepsilon \le \varepsilon_0$ and initial water-wave data matching the modulated wave packet $\varepsilon \operatorname{Re}(A(\varepsilon x, 0) e^{\mathrm{i} k_0 x})$ plus its second-harmonic Stokes corrector up to $O(\varepsilon^{3/2})$ in Sobolev norm, the unique solution of the full two-dimensional infinite-depth gravity water-wave system exists on the entire $O(\varepsilon^{-2})$ modulation time interval $[0, T_0 / \varepsilon^2]$ and its Eulerian free-surface elevation $\eta^\varepsilon(x, t)$ satisfies

$$
\sup_{t \in [0, T_0 / \varepsilon^2]} \left\| \eta^\varepsilon(\cdot, t) - \varepsilon \operatorname{Re}\left( A\left(\varepsilon(\cdot - c_g t), \varepsilon^2 t\right) e^{\mathrm{i}(k_0 \cdot - \omega_0 t)} \right) \right\|_{L^\infty(\mathbb{R})} \le C \varepsilon^{3/2}.
$$

## Remarks

Totz and Wu (2012) prove their energy estimates in Wu's holomorphic/Lagrangian coordinates—where surface particles experience forward Stokes drift $U_s = \omega_0 k_0 |\varepsilon A|^2$, shifting the Lagrangian carrier frequency relative to the Eulerian frequency—and recover the Eulerian free-surface approximation by inverting the horizontal coordinate map. An analogous rigorous finite-depth Eulerian NLS justification was proved by Düll, Schneider, and Wayne (2016).

## Depends on

- [Deep-water focusing cubic nonlinear Schrödinger wave-packet envelope](deep-water-focusing-cubic-nls-envelope-equation.md)
- [Wu's almost-global 2D and global 3D small-data gravity water-wave theorems](../hamiltonian-and-well-posedness/global-and-almost-global-small-data-water-waves.md)

## Proof depends on

- [Deep-water focusing cubic nonlinear Schrödinger wave-packet envelope](deep-water-focusing-cubic-nls-envelope-equation.md)
- [Wu's almost-global 2D and global 3D small-data gravity water-wave theorems](../hamiltonian-and-well-posedness/global-and-almost-global-small-data-water-waves.md)

## Expansion

A complete expansion splits this proof into: (1) Wu's holomorphic/Lagrangian normal-form transformation of the 2D infinite-depth water-wave equations eliminating quadratic non-resonant terms; (2) construction of the multi-scale wave-packet approximation including non-resonant second-harmonic and higher-order correctors with $O(\varepsilon^{7/2})$ residual; (3) cubic-order energy estimates for the error equation over $O(\varepsilon^{-2})$ times in Lagrangian coordinates (accounting for the $O(\varepsilon^2)$ Stokes drift); and (4) inversion of the horizontal Lagrangian-to-Eulerian map yielding the stated Eulerian $L^\infty$ free-surface error bound.

## Sources

- N. Totz and S. Wu, *A rigorous justification of the modulation approximation to the 2D full water wave problem*, Commun. Math. Phys. 310(3) (2012), 817–883, Theorem 1.1, [DOI:10.1007/s00220-012-1422-2](https://doi.org/10.1007/s00220-012-1422-2).
- W.-P. Düll, G. Schneider, and C. E. Wayne, *Justification of the nonlinear Schrödinger equation for the evolution of gravity driven 2D surface water waves in a canal of finite depth*, Arch. Ration. Mech. Anal. 220(2) (2016), 543–602, [DOI:10.1007/s00205-015-0937-z](https://doi.org/10.1007/s00205-015-0937-z).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 8, Section 8.3, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
