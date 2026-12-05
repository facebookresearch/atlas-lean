# TE and TM modes of a rectangular PEC waveguide and nonexistence of TEM modes

In a lossless homogeneous PEC rectangular waveguide $[0,a]\times[0,b]$, source-free harmonic modes decouple into $\mathrm{TE}_{mn}$ and $\mathrm{TM}_{mn}$ families with cutoff wavenumbers $k_{c,mn}^2 = (m\pi/a)^2 + (n\pi/b)^2$, while no nontrivial TEM mode exists in any hollow simply connected PEC guide.

**Theorem.** Let $a, b > 0$, permittivity $\varepsilon > 0$, permeability $\mu > 0$, phase speed $v = (\varepsilon\mu)^{-1/2}$, and angular frequency $\omega > 0$. Consider time-harmonic waveguide fields with $z, t$-dependence $e^{i(\beta z - \omega t)}$ inside the hollow perfectly conducting (PEC) waveguide $D\times\mathbb{R}$ (with tangential $\mathbf{E}$ and normal $\mathbf{H}$ vanishing on $\partial D\times\mathbb{R}$).

**1. Nonexistence of hollow-guide TEM modes.** On any bounded simply connected piecewise-smooth (Lipschitz) cross-section $D \subset \mathbb{R}^2$, if $E_z \equiv 0$ and $H_z \equiv 0$ with $\beta = \omega/v$, then the transverse electric field satisfies $\nabla_\perp\times\mathbf{E}_\perp = \mathbf{0}$ and $\nabla_\perp\cdot\mathbf{E}_\perp = 0$ on $D$, so $\mathbf{E}_\perp = -\nabla_\perp\phi$ for a harmonic potential $\phi$ constant on the connected boundary $\partial D$; by the maximum principle $\phi$ is constant and $\mathbf{E}_\perp \equiv \mathbf{0}$, $\mathbf{H}_\perp \equiv \mathbf{0}$.

**2. Rectangular $\mathrm{TE}_{mn}$ and $\mathrm{TM}_{mn}$ modes.** For $D = (0, a)\times(0, b)$, separating variables in the transverse Helmholtz equation $(\nabla_\perp^2 + k_c^2)\psi = 0$ gives:

- **$\mathrm{TM}_{mn}$ modes ($H_z \equiv 0$, $m \ge 1, n \ge 1$):** $E_z(x, y) = E_0 \sin(m\pi x/a)\sin(n\pi y/b)$ (Dirichlet boundary condition on $\partial D$);
- **$\mathrm{TE}_{mn}$ modes ($E_z \equiv 0$, $m, n \ge 0$, $(m, n) \ne (0, 0)$):** $H_z(x, y) = H_0 \cos(m\pi x/a)\cos(n\pi y/b)$ (Neumann boundary condition on $\partial D$).

In both families the cutoff wavenumber $k_{c,mn}$ and longitudinal propagation constant $\beta$ obey

$$
k_{c,mn}^2 = \left(\frac{m\pi}{a}\right)^2 + \left(\frac{n\pi}{b}\right)^2, \qquad \beta^2 = \omega^2\varepsilon\mu - k_{c,mn}^2,
$$

with real propagating $\beta > 0$ iff $\omega > \omega_{c,mn} := v\,k_{c,mn}$. When $a > b$, the lowest cutoff is the fundamental $\mathrm{TE}_{10}$ mode at $\omega_{c,10} = \pi v / a$.

## Context

Generalizes the single $\mathrm{TE}_{10}$ waveguide mode to the full rectangular TE/TM modal spectrum and proves the topological obstruction against TEM propagation in hollow single-conductor guides.

## Depends on

- [TE10 dispersion relation](../electromagnetic-fields-and-waves/te10-mode-of-a-rectangular-waveguide/te10-dispersion.md)
- [Phase, group and front velocity for the dispersion relation $\omega^2 = c^2k^2 + \omega_c^2$](../electromagnetic-radiation-foundations/phase-group-and-front-velocity-above-a-cutoff.md)

## Proof depends on

- [TE10 dispersion relation](../electromagnetic-fields-and-waves/te10-mode-of-a-rectangular-waveguide/te10-dispersion.md)
- [The electric field vanishes in an empty cavity of a conductor](../electrostatics/field-in-an-empty-cavity-of-a-conductor.md)

## Expansion

Write the curl equations in transverse and longitudinal components to express $\mathbf{E}_\perp, \mathbf{H}_\perp$ in terms of $\nabla_\perp E_z$ and $\nabla_\perp H_z$ whenever $k_c^2 = \omega^2\varepsilon\mu - \beta^2 \ne 0$. For $k_c = 0$ (TEM), $\mathbf{E}_\perp = -\nabla_\perp\phi$ with $\Delta_\perp\phi = 0$ and $\phi|_{\partial D} = \text{const}$ forces $\mathbf{E}_\perp = \mathbf{0}$ on simply connected $D$. On $(0,a)\times(0,b)$, the Dirichlet and Neumann Laplacian eigenfunctions yield $\mathrm{TM}_{mn}$ and $\mathrm{TE}_{mn}$ directly.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Chapter 8, Sections 8.2–8.4, pp. 356–365.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II (Basic Books, 2010), Chapter 24, [official online edition](https://www.feynmanlectures.caltech.edu/II_24.html).
