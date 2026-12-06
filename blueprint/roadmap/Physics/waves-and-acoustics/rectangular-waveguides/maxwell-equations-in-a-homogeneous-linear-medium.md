# Maxwell's equations in a homogeneous linear medium

Let $\Omega \subseteq \mathbb R^3$ be open, $J \subseteq \mathbb R$ an open interval, and $\epsilon > 0$, $\mu > 0$ and $\sigma \ge 0$ the
permittivity, permeability and conductivity of a homogeneous isotropic linear medium filling $\Omega$. A pair of continuously
differentiable vector fields $E, H : \Omega \times J \to \mathbb R^3$ solves the source-free Maxwell equations in this medium if

$$\nabla \cdot E = 0, \qquad \nabla \cdot H = 0, \qquad \nabla \times E = -\mu \frac{\partial H}{\partial t}, \qquad
\nabla \times H = \sigma E + \epsilon \frac{\partial E}{\partial t}.$$

**Material model (SI).** In the rest frame of the homogeneous medium, $D=\epsilon E$, $B=\mu H$ and $J_{\rm cond}=\sigma E$ are constitutive assumptions. The constants $\epsilon,\mu,\sigma$ have units F/m, H/m and S/m. No free charge or impressed current is included; the conduction current need not vanish. The vacuum is the case $\epsilon = \epsilon_0$, $\mu = \mu_0$, $\sigma = 0$; a lossless medium has $\sigma = 0$. The equations predict what the fields do **given** these material coefficients; measuring them is a separate problem.

**Consequence of the curl equations.**
For twice continuously differentiable fields the curl equations give $\partial_t (\nabla \cdot H) = 0$ and
$\epsilon\, \partial_t (\nabla \cdot E) = -\sigma\, \nabla \cdot E$, so the divergence equations hold for all times once they hold at
one time.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. H. Staelin, [*Electromagnetics and Applications*, §2.5, “Maxwell’s equations and media”](https://phys.libretexts.org/Bookshelves/Electricity_and_Magnetism/Electromagnetics_and_Applications_%28Staelin%29/02%3A_Introduction_to_Electrodynamics/2.05%3A_Electric_and_magnetic_fields_in_media), the four displayed Maxwell equations followed by $D=\epsilon E$, $B=\mu H$ and $J=\sigma E$; setting the free-charge density to zero gives the system above.
- J. D. Jackson, *Classical Electrodynamics*, 3rd edition, Wiley, 1999, Chapter 6 (the macroscopic Maxwell equations and constitutive relations).
- D. M. Pozar, *Microwave Engineering*, 4th edition, Wiley, 2012, Chapter 1 (Maxwell's equations in material media).
