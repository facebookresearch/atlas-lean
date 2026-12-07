# Einstein relation for Brownian motion

A particle of mass $m$ in a fluid at temperature $T$, with linear drag of mobility $\mu$ and thermal forcing consistent with equipartition, has mean squared displacement $\mathbb E|\Delta\mathbf x|^2\sim2dDt$ in $d$ dimensions as $t\to\infty$, with diffusion coefficient $D = \mu k_BT$.

Model (Langevin): each velocity component solves $m\,dv = -(v/\mu)\,dt+\sqrt{2k_BT/\mu}\,dW$ with independent standard Brownian motions $W$, $m,\mu,T>0$, started from its stationary law, which is Gaussian with variance $k_BT/m$ as [equipartition](equipartition-for-a-quadratic-degree-of-freedom.md) requires; $\mu$ is the [mobility](drift-velocity-mobility-and-conductivity.md) (drift velocity per unit force). With $\tau_p = m\mu$ and $D = \mu k_BT$, the displacement over time $t\ge0$ satisfies

$$\mathbb E|\mathbf x(t)-\mathbf x(0)|^2 = 2dD\left(t-\tau_p\left(1-e^{-t/\tau_p}\right)\right).$$

Hence it is $2dDt-2dD\tau_p+o(1)$ as $t\to\infty$ (diffusive) and $d\,(k_BT/m)\,t^2+O(t^3)$ as $t\to0$ (ballistic). For a sphere of radius $a$ in a fluid of viscosity $\eta$ with Stokes drag, $\mu = 1/(6\pi\eta a)$ and $D = k_BT/(6\pi\eta a)$.

## Remarks

The relation $D = k_BT/\zeta$, with $\zeta = 1/\mu$ the drag coefficient, is also stated from two balances, of the force density against the osmotic pressure gradient and of the drift flux against the diffusive flux, for a linear drag $\zeta$ in place of the Stokes drag $6\pi\eta a$: [the Einstein relation from the balance of fluxes](einstein-relation.md).

## Depends on

- [Equipartition for a quadratic degree of freedom](equipartition-for-a-quadratic-degree-of-freedom.md)
- [Drift velocity, mobility and conductivity in the relaxation-time model](drift-velocity-mobility-and-conductivity.md)

## Proof depends on

- [Equipartition for a quadratic degree of freedom](equipartition-for-a-quadratic-degree-of-freedom.md)

## Expansion

The stationary velocity is an Ornstein–Uhlenbeck process with covariance $(k_BT/m)e^{-|s|/\tau_p}$; the noise strength is fixed so that this variance is the equipartition value (fluctuation–dissipation). Integrating the covariance twice over $[0,t]^2$ gives the formula per component. Equivalently, $z = d\langle x^2\rangle/dt$ obeys $m\,dz/dt + z/\mu = 2k_BT$ when the mean squared velocity stays $k_BT/m$ (Intaglietta's notes, Eqs. (1)–(11), with friction coefficient $f = 1/\mu$); the stationary start gives $z(0) = 0$, which fixes the integration constant, and integrating once more gives the formula, while the notes keep only the large-time limit, Eqs. (12)–(14). The large-time law alone follows from Einstein's balance of drift against diffusion in a gravitational field, as in the sources.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 41-1 and 41-4: [Chapter 41](https://www.feynmanlectures.caltech.edu/I_41.html).
- M. Intaglietta, Brownian motion and diffusion, guest lecture notes for BENG 221, University of California San Diego, Eqs. (1)–(14): [lecture notes](https://isn.ucsd.edu/courses/beng221/lectures/beng221-Brownian-motion-notes.pdf).
- A. Einstein, Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen, *Annalen der Physik* 322 (1905) 549–560, [doi:10.1002/andp.19053220806](https://doi.org/10.1002/andp.19053220806).
