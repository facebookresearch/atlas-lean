# Born Ion Solvation Free Energy

Transferring a charged conducting sphere from vacuum into a linear dielectric changes its electrostatic free energy by $-\frac{q^2}{8\pi\varepsilon_0a}\left(1-\frac{1}{\varepsilon_r}\right)$, which is negative whenever $\varepsilon_r>1$.

Model an ion as a conducting sphere of radius $a>0$ carrying total charge $q\in\mathbb{R}$, surrounded by a homogeneous, isotropic, linear dielectric of relative permittivity $\varepsilon_r>0$ filling $\lvert x\rvert>a$ (SI units, vacuum permittivity $\varepsilon_0$). The potential of the sphere carrying charge $q'$ is $\phi(q')=q'/(4\pi\varepsilon_0\varepsilon_ra)$, and the reversible isothermal charging work is

$$
W(\varepsilon_r)=\int_0^{q}\phi(q')\,dq'=\frac{q^2}{8\pi\varepsilon_0\varepsilon_ra}.
$$

The solvation free energy, defined as the difference of charging works in the medium and in vacuum, is

$$
\Delta G=W(\varepsilon_r)-W(1)=-\frac{q^2}{8\pi\varepsilon_0a}\left(1-\frac{1}{\varepsilon_r}\right).
$$

In particular $\Delta G\leq 0$ for $\varepsilon_r\geq 1$, with equality iff $q=0$ or $\varepsilon_r=1$, and $\Delta G$ equals the difference of the field energies $\frac12\int_{\lvert x\rvert>a}\mathbf{E}\cdot\mathbf{D}\,dx$ in the two media.

## Context

The Born formula is the founding result of continuum solvation theory and remains the basis of generalized Born and polarizable continuum models of ionic and molecular solvation energies.

## Depends on

None.

## Proof depends on

None.

## Expansion

The exterior Dirichlet problem for Laplace's equation with constant boundary potential and prescribed total charge has the unique decaying solution $q'/(4\pi\varepsilon_0\varepsilon_r\lvert x\rvert)$, giving the stated sphere potential. Integrating the potential against the charge increment gives the charging work, and the field-energy identity follows from evaluating $\frac{\varepsilon_0\varepsilon_r}{2}\int_a^\infty\lvert\mathbf{E}\rvert^2 4\pi r^2dr$. Prerequisites are uniqueness for exterior electrostatic problems with decay at infinity, the relation between reversible work and free energy for linear dielectrics at fixed temperature, and elementary radial integrals.

## Sources

- M. Born, Volumen und Hydratationswarme der Ionen, Z. Phys. 1 (1920) 45-48. [doi:10.1007/BF01881023](https://doi.org/10.1007/BF01881023)
