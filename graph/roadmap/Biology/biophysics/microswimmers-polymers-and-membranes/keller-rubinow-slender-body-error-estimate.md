# Keller-Rubinow slender-body theory and its rigorous error estimate

Keller and Rubinow approximated the velocity of a thin closed fibre in Stokes flow by a nonlocal operator applied to its force density; Mori, Ohm and Spirn proved the centreline velocity error is $O(\varepsilon|\log\varepsilon|^{3/2})$ and the exterior field error $O(\varepsilon|\log\varepsilon|)$.

Let $\Gamma$ be a closed curve of length $1$ with unit-speed $C^2$ parametrization $X(s)$, $s\in\mathbb{R}/\mathbb{Z}$, curvature at most $\kappa_{\max}$ and chord-arc constant $c_\Gamma>0$. For $0<\varepsilon<\varepsilon_0(\kappa_{\max},c_\Gamma)$ let $\Sigma_\varepsilon$ be the tube of radius $\varepsilon$ about $\Gamma$ with surface coordinates $(s,\theta)$, surface Jacobian $J_\varepsilon(s,\theta)$ per unit centreline arclength, and unit normal $\mathbf n$ pointing into the fibre, and let $\Omega_\varepsilon$ be its exterior and $\mathbf f\in C^1(\Gamma)$. The slender-body PDE asks for a weak solution $(\mathbf u,p)\in D^{1,2}(\Omega_\varepsilon)\times L^2(\Omega_\varepsilon)$ of the unit-viscosity Stokes equations with $\mathbf u$ constant on each cross-section, $\mathbf u=\bar{\mathbf u}(s)$, and

$$
\int_0^{2\pi}(\sigma\mathbf n)(s,\theta)\,J_\varepsilon(s,\theta)\,d\theta=\mathbf f(s)
$$

(Mori-Ohm-Spirn Eq. (1.19)). Let $(\mathbf u_{\mathrm{SB}},p_{\mathrm{SB}})$ be their Keller-Rubinow field, Eq. (1.16), and $\mathbf u^{\mathrm{KR}}$ the centreline velocity of Eq. (1.18).

**Theorem (Keller and Rubinow, 1976; Mori, Ohm and Spirn, 2020).** Under the hypotheses above the slender-body PDE has a unique weak solution, and there is $C$ depending only on $\kappa_{\max}$ and $c_\Gamma$ such that

$$
\|\mathbf u-\mathbf u_{\mathrm{SB}}\|_{D^{1,2}(\Omega_\varepsilon)}+\|p-p_{\mathrm{SB}}\|_{L^2(\Omega_\varepsilon)}\le C\varepsilon|\log\varepsilon|\,\|\mathbf f\|_{C^1},\qquad \|\bar{\mathbf u}-\mathbf u^{\mathrm{KR}}\|_{L^2(\Gamma)}\le C\varepsilon|\log\varepsilon|^{3/2}\|\mathbf f\|_{C^1}.
$$

## Depends on

None.

## Proof depends on

- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/incompressible-navier-stokes-weak-solutions/divergence-free-sobolev-spaces-and-helmholtz-projection.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weak formulation of the slender-body PDE in divergence-free exterior spaces with the fibre-integrity boundary conditions and the Jacobian-weighted traction condition
2. Trace and pressure estimates on the slender body with constants controlled by curvature and chord-arc bounds
3. Comparison with the Keller-Rubinow field of Mori-Ohm-Spirn Eq. (1.16) and centreline operator (1.18), giving their Theorem 1.3 bounds

## Sources

- [J. B. Keller and S. I. Rubinow, *Slender-body theory for slow viscous flow*, J. Fluid Mech. 75 (1976), 705-714](https://doi.org/10.1017/S0022112076000475)
- [Y. Mori, L. Ohm and D. Spirn, *Theoretical justification and error analysis for slender body theory*, Comm. Pure Appl. Math. 73 (2020), 1245-1314](https://doi.org/10.1002/cpa.21872)
