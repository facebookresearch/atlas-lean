# A pressure shift decouples the linearised equations of Model H at rest

Take deterministic Model H on $\mathbb R^d$ for an integer $d\ge 1$ and
an open time interval. Let the density $\rho$, viscosity $\eta$, mobility
$M$ and gradient coefficient $\kappa$ be positive constants. Use the bulk
energy density $f(s)=as^2/2+bs^4/4$ with real $a$ and $b>0$. The chemical
potential is $\mu=f'(\phi)-\kappa\Delta\phi$ and the composition force in
the momentum equation is $-\phi\nabla\mu$.

Consider smooth perturbations of a constant composition $c\in\mathbb R$,
zero velocity and constant pressure $p_0$. Write $h,v,\pi$ for the
coefficients of $\varepsilon$ in the composition, velocity and pressure,
respectively. Put

$$
w=(a+3bc^2)h-\kappa\Delta h,\qquad \Pi=\pi+cw.
$$

The equations obtained by setting the first-order coefficients of the
Model H residuals to zero are equivalent, under this change of pressure,
to

$$
\partial_t h=M\Delta w,\qquad
\rho\,\partial_t v=-\nabla\Pi+\eta\Delta v,\qquad
\nabla\cdot v=0.
$$

In particular the composition equation is the linearisation of the
no-flow law $\partial_t\phi=M\Delta\mu$ at the same $c$. No sign
condition on $f''(c)$ is required.

## Depends on

- [Thermal fluctuations and momentum feedback in Model H](model-h.md), with the random current and stress set to zero.
- [Phase-field energy and chemical potential](../ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

None beyond the displayed constitutive laws and elementary differentiation.

## Expansion

Check the force and pressure conventions against the source. Separate the
first variation of the chemical potential from the change of pressure in
the momentum equation.

## Sources

- M. E. Cates and E. Tjhung, *Theories of binary fluid mixtures: from
  phase-separation kinetics to active emulsions*, J. Fluid Mech. 836
  (2018), P1, doi:10.17863/CAM.17827, §3.1 (3.3) and §4 (4.3)–(4.6),
  (4.9)–(4.10), for the model conventions. The first-order pressure
  change and the decoupled equations are derived here.
