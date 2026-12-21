# Linearised water-wave problem over a flat bed

Let $g,H>0$. Consider the irrotational free-boundary Euler system for an inviscid,
incompressible liquid of constant density, with gravity of magnitude $g$ directed
vertically downwards, constant external pressure and no surface tension. Linearise
about rest with the surface at height $z=0$ and a fixed impermeable bed at $z=-H$.
Keep only first-order terms in the displacement, its slope and the perturbed flow;
the surface conditions are imposed at the rest level.

Write $X=(x,y)\in\mathbb R^2$ for horizontal position, $z$ for height increasing
upwards and $t\in\mathbb R$ for time. The unknowns are the elevation $\eta(X,t)$
and a potential $\phi(X,z,t)$ for $-H\le z\le0$, both real. The spatial gradient
of $\phi$ gives the velocity. Choose the additive function of time in $\phi$
to set the Bernoulli constant to zero.

For a **classical solution of the linearised gravity-wave problem**, require
$\eta$ to be $C^1$ in horizontal position and time. Require $\phi$ to be
spatially $C^2$ in $-H<z<0$ and jointly $C^1$ in $(x,y,z,t)$ up to both
horizontal boundaries. Take boundary derivatives as continuous traces from
the interior. The equations hold pointwise for every $X,t$:

$$
\begin{aligned}
\phi_{xx}+\phi_{yy}+\phi_{zz}&=0 &&(-H<z<0),\\
\phi_z&=0 &&(z=-H),\\
\eta_t&=\phi_z &&(z=0),\\
\phi_t+g\eta&=0 &&(z=0).
\end{aligned}
$$

The last two equations are the kinematic and dynamic conditions, respectively.

## Depends on

- [Irrotational free-boundary Euler water-wave system](../../../Physics/free-boundary-water-waves/hamiltonian-and-well-posedness/incompressible-euler-free-boundary-water-waves.md)

## Proof depends on

None.

## Sources

- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf),
  Cambridge lecture notes, PDF dated 10 June 2026, §4.1, (4.1), p. 111;
  §§4.1.1–4.1.2, pp. 113–115, (4.3)–(4.9), including Laplace's equation on p. 113.
  Here the time function in (4.9) is absorbed into the potential.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 227, (1)–(6), pp. 363–364
  (fixed boundaries and choice of potential); Art. 255, (1)–(4), pp. 429–430
  (two horizontal coordinates); Art. 257, (1), p. 440 (flat bed). The potential
  here is the negative of Lamb's. The continuity and trace requirements above
  specify the classical interpretation used here, not a regularity conclusion.
