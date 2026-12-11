# Self-propelled half-integer disclinations and active nematic turbulence

In two-dimensional active nematics, polar asymmetry of a $+1/2$ comet disclination converts active stress $\nabla\cdot(-\zeta\mathbf{Q})$ into a nonzero self-propulsion velocity $v_{+1/2} \propto \zeta R / \eta$, whereas threefold symmetry leaves $-1/2$ defects immobile, driving defect-pair unbinding and chaotic active turbulence.

**Theorem (Giomi–Bowick–Ma–Marchetti 2013; Doostmohammadi–Ignés-Mullol–Yeomans–Sagués 2018).** Consider a two-dimensional incompressible active nematic with Stokes viscosity $\eta > 0$, Frank rigidity $K > 0$, activity $\zeta \neq 0$, and an isolated topological disclination of winding number $m \in \{+1/2, -1/2\}$ centered at the origin with asymptotic director angle $\theta(\varphi) = m\varphi + \theta_0$.

**1. (Asymmetric defect self-propulsion.)** Computing the active force density $\mathbf{f}^{\mathrm{act}} = -\zeta \nabla\cdot\mathbf{Q}$ around the defect core and solving the two-dimensional Stokes equation in a disk of radius $R$ (or with substrate friction $\Gamma > 0$ introducing screening length $\ell_{\mathrm{scr}} = \sqrt{\eta/\Gamma}$) yields a strictly nonzero core advection velocity for a $+1/2$ comet defect oriented along its symmetry axis $\hat{\mathbf{e}}$,

$$
\mathbf{v}_{+1/2} \propto \frac{\zeta R}{\eta}\, \hat{\mathbf{e}} \quad \left(\text{or } \propto \frac{\zeta \ell_{\mathrm{scr}}}{\eta}\, \hat{\mathbf{e}} \text{ with friction}\right),
$$

moving toward the comet head for extensile $\zeta > 0$ and toward the tail for contractile $\zeta < 0$, whereas the threefold-symmetric $-1/2$ defect has zero self-propulsion velocity $\mathbf{v}_{-1/2} = \mathbf{0}$.

**2. (Active length scale and defect proliferation.)** Balancing active stress $|\zeta|$ against Frank elasticity $K$ defines the intrinsic **active length scale** $\ell_a = \sqrt{K / |\zeta|}$; when system size $L \gg \ell_a$, bend/splay walls destabilize into continuous creation and annihilation of $\pm 1/2$ disclination pairs (active turbulence).

## Depends on

- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)
- [Spontaneous-flow instability threshold in a confined active gel slab](spontaneous-flow-transition-in-a-confined-active-gel-slab.md)

## Proof depends on

- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)
- [Spontaneous-flow instability threshold in a confined active gel slab](spontaneous-flow-transition-in-a-confined-active-gel-slab.md)

## Expansion

Expand this frontier active-defect umbrella into precise analytical sub-pages:

1. **Active force density of $\pm 1/2$ disclinations:** Evaluate $\mathbf{f}^{\mathrm{act}} = -\zeta\nabla\cdot(\mathbf{n}\otimes\mathbf{n} - \frac{1}{2}\mathbf{I})$ explicitly in polar coordinates $(r, \varphi)$ for $\theta = \pm\frac{1}{2}\varphi$ and prove angular cancellation for $m = -1/2$ versus nonvanishing dipole force for $m = +1/2$.
2. **Screened 2D Stokes flow around a $+1/2$ defect:** Solve $(\eta \Delta - \Gamma)\mathbf{v} - \nabla p + \mathbf{f}^{\mathrm{act}} = \mathbf{0}$, $\nabla\cdot\mathbf{v} = 0$ explicitly via Bessel functions to derive the exact propulsion speed $v_{+1/2}(\zeta, \eta, \Gamma)$.
3. **Unbinding threshold of a $\pm 1/2$ pair:** Compare the elastic attraction between the two defects with the active self-propulsion of the $+1/2$ defect to find the separation above which the pair unbinds.

## Sources

- L. Giomi, M. J. Bowick, X. Ma, and M. C. Marchetti, "Defect annihilation and proliferation in active nematics", *Physical Review Letters* 110 (2013), 228101, [doi:10.1103/PhysRevLett.110.228101](https://doi.org/10.1103/PhysRevLett.110.228101).
- A. Doostmohammadi, J. Ignés-Mullol, J. M. Yeomans, and F. Sagués, "Active nematics", *Nature Communications* 9 (2018), 3246, [doi:10.1038/s41467-018-05666-8](https://doi.org/10.1038/s41467-018-05666-8).
