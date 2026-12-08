# Shallow-water Boussinesq scaling regime for water waves

In finite constant depth $h > 0$, balancing weak nonlinearity $\varepsilon = a/h \ll 1$ against weak dispersion $\mu = (h/\lambda)^2 \ll 1$ in the Ursell regime $\varepsilon \sim \mu$ defines the dispersive Boussinesq shallow-water approximation of the Zakharov–Craig–Sulem system.

Let $g > 0$, $h > 0$, let $a > 0$ be a characteristic wave amplitude, and let $\lambda > 0$ be a characteristic horizontal wavelength. Define the dimensionless **nonlinearity parameter** $\varepsilon := a/h$, the **shallowness parameter** $\mu := (h/\lambda)^2$, and the **Ursell number** $\mathrm{Ur} := \varepsilon / \mu = a \lambda^2 / h^3$. Rescaling horizontal position by $\lambda$, time by $\lambda / \sqrt{gh}$, elevation by $a$, and surface velocity potential by $a \lambda \sqrt{g/h}$, the dimensionless Zakharov–Craig–Sulem system is

$$
\partial_t \eta - \frac{1}{\mu} G_\mu(\varepsilon \eta) \psi = 0, \qquad \partial_t \psi + \eta + \frac{\varepsilon}{2}|\nabla\psi|^2 - \frac{\varepsilon}{2\mu} \frac{(G_\mu(\varepsilon\eta)\psi + \varepsilon\mu \nabla\eta \cdot \nabla\psi)^2}{1 + \varepsilon^2 \mu |\nabla\eta|^2} = 0.
$$

In the **Boussinesq scaling regime** $\varepsilon \sim \mu \ll 1$ ($\mathrm{Ur} = O(1)$), truncating the dimensionless water-wave system at $O(\varepsilon, \mu)$ yields the classical **Boussinesq shallow-water system** for $(\eta, u = \nabla\psi)$:

$$
\partial_t \eta + \nabla \cdot \left((1 + \varepsilon\eta) u\right) + \frac{\mu}{3}\Delta(\nabla \cdot u) = 0, \qquad \partial_t u + \nabla\eta + \varepsilon (u \cdot \nabla) u = 0,
$$

together with its family of $abcd$-Boussinesq systems (asymptotically equivalent up to $O(\varepsilon^2, \varepsilon\mu, \mu^2)$) obtained by expressing the horizontal velocity at a chosen depth $z_\theta \in [-1, 0]$.

## Remarks

The dispersive $\frac{\mu}{3}\Delta(\nabla\cdot u)$ term arises from the formal shallow-water expansion $\frac{1}{\mu} G_\mu(\varepsilon \eta)\psi = -\nabla \cdot ((1 + \varepsilon\eta)\nabla\psi) - \frac{\mu}{3}\Delta^2\psi + O(\mu^2, \varepsilon\mu)$ (Lannes 2013, Chapter 5).

## Depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](../hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](../hamiltonian-and-well-posedness/dirichlet-neumann-shape-derivative-and-taylor-expansion.md)
- [Linear shallow-water equations imply the wave equation](../../../EarthScience/geophysical-fluid-dynamics/linear-shallow-water-waves/shallow-water-wave-eq.md)
- [Conservative and primitive shallow-water systems agree on smooth flows](../../../EarthScience/geophysical-fluid-dynamics/nonlinear-shallow-water-equations/shallow-water-conservative-iff-primitive.md)

## Proof depends on

None.

## Sources

- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 1 (Section 1.2.2) and Chapter 5 (Sections 5.1–5.2), [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
- W. Craig, *An existence theory for water waves and the Boussinesq and Korteweg–de Vries scaling limits*, Commun. Partial Differ. Equ. 10(8) (1985), 787–1003, [DOI:10.1080/03605308508820396](https://doi.org/10.1080/03605308508820396).
