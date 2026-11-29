# Debye screening near a charged plane in an electrolyte

In a symmetric electrolyte with Boltzmann-distributed ions, the linearized Poisson equation makes the potential of a charged plane decay as $e^{-x/D}$, with Debye length $D = \sqrt{\epsilon_0 kT/(2 n_0 q_e^2)}$.

Let $n_0 > 0$ (ion density of each sign far from the plane), $q_e > 0$, $T > 0$, $k > 0$ and $\epsilon_0 > 0$. In the region $x > 0$ beside a plane at $x = 0$ carrying surface charge $\sigma$, the one-dimensional Poisson–Boltzmann equation for monovalent ions of charges $\pm q_e$ is

$$\phi''(x) = -\frac{q_e n_0}{\epsilon_0} \big(e^{-q_e\phi/kT} - e^{q_e\phi/kT}\big) = \frac{2 q_e n_0}{\epsilon_0} \sinh\frac{q_e \phi}{kT} .$$

Its right side is $\phi/D^2 + O(\phi^3)$ as $\phi \to 0$, with

$$D^2 = \frac{\epsilon_0 k T}{2 n_0 q_e^2} .$$

For the linearized equation $\phi'' = \phi/D^2$ on $[0, \infty)$: every $C^2$ solution is $A e^{-x/D} + B e^{x/D}$; it is bounded exactly when $B = 0$; and the bounded solution with the boundary field $E_x(0) = -\phi'(0) = \sigma/\epsilon_0$ is

$$\phi(x) = \frac{\sigma D}{\epsilon_0}\, e^{-x/D}, \qquad E_x(x) = \frac{\sigma}{\epsilon_0}\, e^{-x/D} .$$

The linearization is accurate where $|q_e \phi| \ll kT$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Taylor series of $\sinh$ is odd, which gives the cubic remainder. The linear equation has constant coefficients; its characteristic roots are $\pm 1/D$. The boundary condition fixes $A = \sigma D/\epsilon_0$. The same screened equation in three dimensions, $(\Delta - D^{-2})\phi = -\rho/\epsilon_0$, has the Yukawa kernel $e^{-r/D}/(4\pi\epsilon_0 r)$ as its point-source solution; the source meets it again for the nuclear force field.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.37); free online edition, California Institute of Technology, [Chapter 7](https://www.feynmanlectures.caltech.edu/II_07.html).
