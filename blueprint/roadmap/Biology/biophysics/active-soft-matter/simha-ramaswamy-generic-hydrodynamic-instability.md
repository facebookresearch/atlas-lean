# Simha–Ramaswamy generic hydrodynamic instability of active nematics

In an unbounded incompressible Stokes active nematic with nonzero activity $\zeta \neq 0$, a uniformly aligned quiescent state is unconditionally linearly unstable at arbitrarily small $|\zeta|$; for $|\lambda| < 1$, extensile suspensions ($\zeta > 0$) destabilize via bend modes and contractile suspensions ($\zeta < 0$) via splay modes.

**Theorem (Simha–Ramaswamy).** Consider the two-dimensional incompressible Stokes active nematic equations with one-constant Frank rigidity $K > 0$, shear viscosity $\eta > 0$, rotational viscosity $\gamma_1 > 0$, flow-alignment parameter $\lambda \in \mathbb{R}$, activity $\zeta \neq 0$, and total stress

$$
\boldsymbol{\sigma} = -p\mathbf{I} + 2\eta\mathbf{D} - \frac{\lambda}{2}(\mathbf{n}\otimes\mathbf{h} + \mathbf{h}\otimes\mathbf{n}) + \frac{1}{2}(\mathbf{n}\otimes\mathbf{h} - \mathbf{h}\otimes\mathbf{n}) - \zeta\mathbf{Q},
$$

linearized about the quiescent uniformly aligned state $\mathbf{v}_0 = \mathbf{0}$, $\mathbf{n}_0 = \hat{\mathbf{x}}$ ($\mathbf{Q}_0 = \hat{\mathbf{x}}\otimes\hat{\mathbf{x}} - \frac{1}{2}\mathbf{I}$). For a plane-wave perturbation $\delta\theta(\mathbf{r}, t) = \hat\theta\, e^{i \mathbf{q}\cdot\mathbf{r} + \sigma(q, \phi) t}$ with wavevector $\mathbf{q} = q(\cos\phi, \sin\phi)$ ($q > 0$, $\phi \in [0, 2\pi)$), eliminating the pressure and Stokes velocity via $\mathbf{q}\cdot\hat{\mathbf{v}} = 0$ yields the exact linear growth rate

$$
\sigma(q, \phi) = \frac{\zeta \cos(2\phi)\bigl(1 + \lambda \cos(2\phi)\bigr)}{2\eta} - \frac{K q^2}{\gamma_1}\left(1 + \frac{\gamma_1}{4\eta}\bigl(1 + \lambda \cos(2\phi)\bigr)^2\right).
$$

Consequently:

**1. (Bend versus splay selection.)** At $q \downarrow 0$, pure bend ($\phi = 0$, $\cos 2\phi = 1$) gives $\sigma(0, 0) = \frac{\zeta(1 + \lambda)}{2\eta}$ and pure splay ($\phi = \pi/2$, $\cos 2\phi = -1$) gives $\sigma(0, \pi/2) = \frac{\zeta(\lambda - 1)}{2\eta}$. Thus for extensile $\zeta > 0$, bend is unstable iff $\lambda > -1$ and splay is unstable iff $\lambda > 1$ (and for $|\lambda| < 1$, extensile systems are bend-unstable while contractile $\zeta < 0$ systems are splay-unstable).

**2. (Zero threshold in unbounded domains.)** Because $\cos(2\phi)(1 + \lambda\cos(2\phi))$ changes sign across $\phi = \pi/4$ for every $\lambda \in \mathbb{R}$, for every $\zeta \neq 0$ there exists an open set of wavevector angles $\phi$ with $\zeta\cos(2\phi)(1 + \lambda\cos(2\phi)) > 0$ and a corresponding critical wavenumber $q_c(\zeta, \phi) > 0$ such that $\sigma(q, \phi) > 0$ for all $0 < q < q_c(\zeta, \phi)$.

## Depends on

- [Active nematic stress and incompressible active nematodynamics](active-nematic-stress-and-hydrodynamic-equations.md)
- [Ericksen inequalities for nonnegativity of the Frank–Oseen energy](ericksen-inequalities-for-frank-elastic-constants.md)

## Proof depends on

- [Active nematic stress and incompressible active nematodynamics](active-nematic-stress-and-hydrodynamic-equations.md)
- [Ericksen inequalities for nonnegativity of the Frank–Oseen energy](ericksen-inequalities-for-frank-elastic-constants.md)
- [Ericksen–Leslie incompressible nematodynamic equations](ericksen-leslie-nematodynamic-equations.md)

## Sources

- R. A. Simha and S. Ramaswamy, "Hydrodynamic fluctuations and instabilities in ordered suspensions of self-propelled particles", *Physical Review Letters* 89 (2002), 058101, [doi:10.1103/PhysRevLett.89.058101](https://doi.org/10.1103/PhysRevLett.89.058101).
- M. C. Marchetti, J. F. Joanny, S. Ramaswamy, T. B. Liverpool, J. Prost, M. Rao, and R. A. Simha, "Hydrodynamics of soft active matter", *Reviews of Modern Physics* 85 (2013), 1143–1189, Section IV.A.1, [doi:10.1103/RevModPhys.85.1143](https://doi.org/10.1103/RevModPhys.85.1143).
