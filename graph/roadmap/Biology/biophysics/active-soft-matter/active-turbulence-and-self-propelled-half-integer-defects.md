# Self-propelled half-integer disclinations and active nematic turbulence

For an isolated disclination with a symmetric core in a two-dimensional active nematic, with specified boundary conditions and no imposed background flow, the polar asymmetry of a $+1/2$ comet disclination converts active stress $\nabla\cdot(-\zeta\mathbf{Q})$ into a nonzero self-propulsion velocity $v_{+1/2} \propto \zeta R / \eta$, whereas the threefold symmetry of a $-1/2$ defect gives it zero self-propulsion. A background flow or another defect can still move either kind. In large systems there is a regime in which this drives defect-pair unbinding and chaotic active turbulence.

**Theorem (Giomi–Bowick–Ma–Marchetti 2013; Doostmohammadi–Ignés-Mullol–Yeomans–Sagués 2018).** Consider a two-dimensional incompressible active nematic with Stokes viscosity $\eta > 0$, Frank rigidity $K > 0$, activity $\zeta \neq 0$, and an isolated topological disclination of winding number $m \in \{+1/2, -1/2\}$ centered at the origin with asymptotic director angle $\theta(\varphi) = m\varphi + \theta_0$. The core velocity depends on the model of the core, on the boundary conditions and on the background flow, so fix them as follows: the core is small and has the symmetry of the defect, with scalar order increasing outward; the flow satisfies no slip at the edge of the disk used below, or decays at infinity in the version with friction; and no background flow is imposed. Other choices, such as an added background flow, can change the core velocity or cancel it.

**1. (Asymmetric defect self-propulsion.)** In this model, computing the active force density $\mathbf{f}^{\mathrm{act}} = -\zeta \nabla\cdot\mathbf{Q}$ around the defect core and solving the two-dimensional Stokes equation in a disk of radius $R$ (or with substrate friction $\Gamma > 0$ introducing screening length $\ell_{\mathrm{scr}} = \sqrt{\eta/\Gamma}$) yields a nonzero core advection velocity for a $+1/2$ comet defect oriented along its symmetry axis $\hat{\mathbf{e}}$, with a proportionality constant that depends on the model of the core and on the boundary conditions,

$$
\mathbf{v}_{+1/2} \propto \frac{\zeta R}{\eta}\, \hat{\mathbf{e}} \quad \left(\text{or } \propto \frac{\zeta \ell_{\mathrm{scr}}}{\eta}\, \hat{\mathbf{e}} \text{ with friction}\right),
$$

moving toward the comet head for extensile $\zeta > 0$ and toward the tail for contractile $\zeta < 0$, whereas the threefold-symmetric $-1/2$ defect has zero self-propulsion velocity $\mathbf{v}_{-1/2} = \mathbf{0}$.

**2. (Active length scale and defect proliferation.)** Balancing active stress $|\zeta|$ against Frank elasticity $K$ defines the intrinsic **active length scale** $\ell_a = \sqrt{K / |\zeta|}$; for system size $L \gg \ell_a$ there is a regime in which bend/splay walls destabilize into continuous creation and annihilation of $\pm 1/2$ disclination pairs (active turbulence). Whether a given system is in this regime also depends on its other parameters, boundary conditions and background flow; it is not a consequence of $L \gg \ell_a$ alone.

## Depends on


- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)
- [Spontaneous-flow instability threshold in a confined active gel slab](spontaneous-flow-transition-in-a-confined-active-gel-slab.md)
- [Active nematic stress and incompressible active nematodynamics](active-nematic-stress-and-hydrodynamic-equations.md)

## Proof depends on


- [Simha–Ramaswamy generic hydrodynamic instability of active nematics](simha-ramaswamy-generic-hydrodynamic-instability.md)
- [Spontaneous-flow instability threshold in a confined active gel slab](spontaneous-flow-transition-in-a-confined-active-gel-slab.md)
- [Separation law for an active disclination pair](active-defect-pair-separation-law.md)

## Expansion

1. **Active force density of half-integer disclinations.** For $\theta=\pm\varphi/2$, evaluate $-\zeta\nabla\cdot(\mathbf n\otimes\mathbf n-\mathbf I/2)$ in polar coordinates. Establish the cancellation of the angular average for charge $-1/2$ and the nonzero polar force component for charge $+1/2$.
2. **Screened Stokes propulsion.** Specify the core and boundary conditions for the incompressible two-dimensional Stokes problem with substrate drag $\Gamma>0$, solve it using Bessel functions, and derive the exact $+1/2$ core propulsion speed as a function of $\zeta$, $\eta$, and $\Gamma$.
3. **Pair unbinding.** The linked separation law gives finite-time annihilation below $2K/(\mu u)$, constant separation at equality, and unbounded growth above it for an aligned pair with constant drag $\mu$ and prescribed outward advection $u>0$. The law takes $u$ as an input; it does not derive it from the hydrodynamic equations.

## Sources

- L. Giomi, M. J. Bowick, X. Ma, and M. C. Marchetti, "Defect annihilation and proliferation in active nematics", *Physical Review Letters* 110 (2013), 228101, [doi:10.1103/PhysRevLett.110.228101](https://doi.org/10.1103/PhysRevLett.110.228101).
- A. Doostmohammadi, J. Ignés-Mullol, J. M. Yeomans, and F. Sagués, "Active nematics", *Nature Communications* 9 (2018), 3246, [doi:10.1038/s41467-018-05666-8](https://doi.org/10.1038/s41467-018-05666-8).
