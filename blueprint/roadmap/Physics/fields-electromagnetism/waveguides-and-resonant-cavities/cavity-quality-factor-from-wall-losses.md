# Perturbative quality factor of a resonant cavity with conducting walls

In the good-conductor skin-depth perturbation regime ($\delta \ll$ cavity size), the unloaded quality factor $Q = \omega_0 U / P_{\mathrm{loss}}$ of a cavity mode $(\mathbf{E}_0, \mathbf{H}_0)$ is governed by its volume-to-surface magnetic energy ratio divided by the wall skin depth $\delta$.

**Theorem.** Let $V \subset \mathbb{R}^3$ be a bounded piecewise-smooth lossless homogeneous cavity with outward unit normal $\mathbf{n}$ pointing from $V$ into good-conductor walls of conductivity $\sigma > 0$ and wall permeability $\mu_w > 0$, filled with permittivity $\varepsilon > 0$ and permeability $\mu > 0$, supporting an ideal PEC eigenmode $(\mathbf{E}_0, \mathbf{H}_0)e^{-i\omega_0 t}$ at resonant frequency $\omega_0 > 0$ with $\int_V |\mathbf{H}_0|^2\,dV > 0$. Define the wall skin depth and surface resistance

$$
\delta = \sqrt{\frac{2}{\omega_0\mu_w\sigma}}, \qquad R_s = \frac{1}{\sigma\delta} = \sqrt{\frac{\omega_0\mu_w}{2\sigma}} > 0.
$$

In the **surface-impedance (Leontovich) perturbation model**, where the tangential wall field is approximated by the ideal PEC magnetic field $\mathbf{H}_{0,t} = \mathbf{n}\times(\mathbf{H}_0\times\mathbf{n})$ (producing surface current $\mathbf{K} = \mathbf{H}_0\times\mathbf{n}$ with outward normal $\mathbf{n}$) and $\mathbf{E}_t \approx (1 - i)R_s(\mathbf{H}_0\times\mathbf{n})$ on $\partial V$:

**1. Stored energy and wall power loss.** Using mode energy equipartition between electric and magnetic energies, the time-averaged total stored electromagnetic energy $U$ and time-averaged Joule power $P_{\mathrm{loss}}$ dissipated in the walls are

$$
U = \frac{\mu}{2}\int_V |\mathbf{H}_0|^2\,dV, \qquad P_{\mathrm{loss}} = \frac{R_s}{2}\oint_{\partial V} |\mathbf{H}_{0,t}|^2\,dS.
$$

**2. Quality factor $Q$.** Whenever $P_{\mathrm{loss}} > 0$, the unloaded **quality factor** $Q = \omega_0 U / P_{\mathrm{loss}}$ satisfies

$$
Q = \frac{\omega_0\mu\int_V |\mathbf{H}_0|^2\,dV}{R_s\oint_{\partial V} |\mathbf{H}_{0,t}|^2\,dS} = \frac{\mu}{\mu_w}\frac{2}{\delta}\frac{\int_V |\mathbf{H}_0|^2\,dV}{\oint_{\partial V} |\mathbf{H}_{0,t}|^2\,dS},
$$

scaling geometrically as the volume-to-surface ratio divided by the skin depth $\delta$.

## Context

Standard perturbative estimate of resonator sharpness and bandwidth $\Delta\omega = \omega_0/Q$ for metallic microwave cavities; relies on $\delta$ being much smaller than all wall radii of curvature and cavity dimensions.

## Depends on

- [Eigenmodes and eigenfrequencies of a rectangular PEC resonant cavity](rectangular-pec-resonant-cavity-modes.md)
- [The attenuation constant is nonnegative for ε, μ, ω > 0 and σ ≥ 0](../electromagnetic-fields-and-waves/plane-waves-in-conductors-and-the-skin-depth/attenuation-constant-nonneg.md)
- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Proof depends on

- [Eigenmodes and eigenfrequencies of a rectangular PEC resonant cavity](rectangular-pec-resonant-cavity-modes.md)
- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Expansion

For any lossless PEC cavity mode, integrating the complex Poynting divergence $\nabla\cdot(\mathbf{E}_0\times\overline{\mathbf{H}_0})$ over $V$ (with $\mathbf{n}\times\mathbf{E}_0 = \mathbf{0}$ on $\partial V$) proves electric–magnetic energy equipartition, so the time-averaged stored energy simplifies to $U = \frac{\mu}{2}\int_V |\mathbf{H}_0|^2\,dV$. Substituting $\mathbf{E}_t = (1 - i)R_s(\mathbf{H}_{0,t}\times\mathbf{n})$ into the outward time-averaged Poynting flux gives

$$
\frac{1}{2}\operatorname{Re}(\mathbf{E}_t\times\overline{\mathbf{H}_{0,t}})\cdot\mathbf{n} = \frac{R_s}{2}|\mathbf{H}_{0,t}|^2.
$$

Integrating over $\partial V$ and forming $\omega_0 U / P_{\mathrm{loss}}$ yields both formulas using $\omega_0\mu_w / R_s = 2/\delta$.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 8.8, Eqs. (8.83)–(8.92), pp. 371–374.
- D. M. Pozar, *Microwave Engineering*, 4th ed. (Wiley, 2012), Section 6.3, pp. 285–288.
- L. D. Landau, E. M. Lifshitz and L. P. Pitaevskii, *Electrodynamics of Continuous Media*, 2nd ed. (Pergamon, 1984), Section 90, [ScienceDirect](https://doi.org/10.1016/B978-0-08-030275-1.X5001-4).
