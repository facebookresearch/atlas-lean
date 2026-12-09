# Spontaneous-flow instability threshold in a confined active gel slab

Confining an incompressible active nematic or polar gel between parallel plates separated by thickness $L > 0$ with parallel anchoring stabilizes the quiescent state up to a finite critical activity $|\zeta_c| \propto K / L^2$, above which the slab bifurcates into spontaneous macroscopic shear flow.

**Theorem (Voituriez–Joanny–Prost).** Consider a two-dimensional incompressible active nematic slab $y \in [0, L]$ ($L > 0$), translation-invariant along $x$, with one-constant Frank rigidity $K > 0$, shear viscosity $\eta > 0$, rotational viscosity $\gamma_1 > 0$, flow-alignment parameter $\lambda \in \mathbb{R} \setminus \{1\}$, and active stress $\boldsymbol{\sigma}^{\mathrm{act}} = -\zeta (\mathbf{n}\otimes\mathbf{n} - \frac{1}{2}\mathbf{I})$. Impose strong parallel director anchoring $\theta(0) = \theta(L) = 0$ and zero net shear stress ($\sigma_{xy} \equiv 0$, free-surface or stress-free boundary condition) for perturbations around the quiescent aligned state $\theta \equiv 0, v_x \equiv 0$.

**1. (Linearized steady-state balance.)** For small tilt angle $\theta(y)$ and shear rate $s(y) = \partial_y v_x(y)$, steady director balance $\frac{K}{\gamma_1}\theta'' + \frac{\lambda - 1}{2} s = 0$ and zero total shear stress $\sigma_{xy} = \eta s + \frac{1 - \lambda}{2} K \theta'' - \zeta \theta = 0$ combine to the Helmholtz eigenvalue equation

$$
\frac{K\bigl(4\eta + \gamma_1(\lambda - 1)^2\bigr)}{2 \gamma_1 (\lambda - 1)}\, \theta''(y) + \zeta\, \theta(y) = 0, \qquad \theta(0) = \theta(L) = 0.
$$

**2. (Critical activity threshold.)** The fundamental mode $\theta(y) = \theta_0 \sin(\pi y / L)$ first bifurcates from the quiescent state at the exact **spontaneous-flow critical activity**

$$
\zeta_c = \frac{\pi^2 K \bigl(4\eta + \gamma_1(\lambda - 1)^2\bigr)}{2 L^2 \gamma_1 (\lambda - 1)},
$$

which agrees identically with setting $\sigma(\pi/L, \pi/2) = 0$ in the Simha–Ramaswamy dispersion relation and scales as $L^{-2}$: for $\lambda > 1$, extensile activity $\zeta > \zeta_c > 0$ drives spontaneous shear flow; for $\lambda < 1$, contractile activity $\zeta < \zeta_c < 0$ drives spontaneous shear flow.

## Depends on

- [Contractile actomyosin active-gel constitutive equations](contractile-actomyosin-active-gel-constitutive-law.md)
- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)

## Proof depends on

- [Contractile actomyosin active-gel constitutive equations](contractile-actomyosin-active-gel-constitutive-law.md)
- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)

## Sources

- R. Voituriez, J. F. Joanny, and J. Prost, "Spontaneous flow transition in active polar gels", *Europhysics Letters* 70 (2005), 404–410, Eqs. (7)–(9), [doi:10.1209/epl/i2004-10501-2](https://doi.org/10.1209/epl/i2004-10501-2).
- M. C. Marchetti, J. F. Joanny, S. Ramaswamy, T. B. Liverpool, J. Prost, M. Rao, and R. A. Simha, "Hydrodynamics of soft active matter", *Reviews of Modern Physics* 85 (2013), 1143–1189, Section IV.A.1, Eq. (47), [doi:10.1103/RevModPhys.85.1143](https://doi.org/10.1103/RevModPhys.85.1143).
