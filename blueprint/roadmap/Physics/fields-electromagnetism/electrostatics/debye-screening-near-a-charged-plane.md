# Debye screening near a charged plane in an electrolyte

In a symmetric electrolyte with Boltzmann-distributed ions, the linearized Poisson–Boltzmann equation makes the potential of a charged plane decay as $e^{-x/D}$, where $D$ is the Debye length $\sqrt{\epsilon kT/(2 n_0 q_e^2)}$.

Let $n_0 > 0$ (the number density of ions of each sign far from the plane), $q_e > 0$, $T > 0$, $k > 0$, and let $\epsilon > 0$ be the absolute permittivity of the solvent ($\epsilon = \epsilon_0$ for the vacuum the source assumes). A plane at $x = 0$ carries the surface charge density $\sigma$, the region $x < 0$ is field-free (as inside the source's colloid particle), and the region $x > 0$ holds monovalent ions of charges $\pm q_e$. The one-dimensional Poisson–Boltzmann equation there is

$$\phi''(x) = -\frac{q_e n_0}{\epsilon} \big(e^{-q_e\phi/kT} - e^{q_e\phi/kT}\big) = \frac{2 q_e n_0}{\epsilon} \sinh\frac{q_e \phi}{kT} .$$

Its right side is $\phi/D^2 + O(\phi^3)$ as $\phi \to 0$, where $D = \lambda_D$ is the [Debye length](../../../Biology/biophysics/membrane-electrostatics-and-mechanics/gouy-chapman/debye.md) of this electrolyte, with charge $q_e$, permittivity $\epsilon$ and concentration $n_0$:

$$D^2 = \frac{\epsilon k T}{2 n_0 q_e^2} .$$

For the linearized equation $\phi'' = \phi/D^2$ on $[0, \infty)$: every $C^2$ solution is $A e^{-x/D} + B e^{x/D}$; it is bounded exactly when $B = 0$; and, since the field vanishes for $x < 0$, Gauss's law at the plane gives the boundary field $E_x(0^+) = -\phi'(0) = \sigma/\epsilon$, so the bounded solution is

$$\phi(x) = \frac{\sigma D}{\epsilon}\, e^{-x/D}, \qquad E_x(x) = \frac{\sigma}{\epsilon}\, e^{-x/D} .$$

This is the small-potential linearization of the problem whose exact decaying solution, for a [prescribed surface charge](../../../Biology/biophysics/membrane-electrostatics-and-mechanics/gouy-chapman/exists-unique-charge.md), is the Gouy–Chapman profile; the linearization is accurate where $|q_e \phi| \ll kT$.

## Expansion

The Taylor series of $\sinh$ is odd, which gives the cubic remainder, and its linear coefficient gives $2 q_e^2 n_0/(\epsilon k T) = 1/\lambda_D^2$. The linear equation has constant coefficients; its characteristic roots are $\pm 1/D$. The boundary condition fixes $A = \sigma D/\epsilon$. The same screened equation in three dimensions, $(\Delta - D^{-2})\phi = -\rho/\epsilon$, has the Yukawa kernel $e^{-r/D}/(4\pi\epsilon r)$ as its point-source solution; the source meets it again for the nuclear force field.

Statement prerequisites:

- [Debye length](../../../Biology/biophysics/membrane-electrostatics-and-mechanics/gouy-chapman/debye.md)

Proof prerequisites:

- [Debye length](../../../Biology/biophysics/membrane-electrostatics-and-mechanics/gouy-chapman/debye.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.39); free online edition, California Institute of Technology, [Chapter 7](https://www.feynmanlectures.caltech.edu/II_07.html).
