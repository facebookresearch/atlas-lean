# Pazo first-order synchronization transition for uniform frequency distributions

For the Kuramoto model with a uniform frequency distribution, the synchronization transition is first order in the thermodynamic limit: at the critical coupling the order parameter jumps from zero to $\pi/4$ and all oscillators lock at once.

Let the continuum Kuramoto model have the uniform frequency density $g(\omega) = (2\gamma)^{-1}$ on $[-\gamma, \gamma]$, $\gamma > 0$, coupling $K > 0$, and let $r(K) \in [0,1]$ denote the order parameter of stationary partially or fully locked states.

**Theorem (Pazo, 2005).** Under the hypotheses above, for $K < K_c = 4\gamma/\pi$ the only stationary solution is incoherent ($r = 0$); at $K = K_c$ every $r \in [0, \pi/4]$ solves the self-consistency equation (partially locked solutions satisfy $r = \pi K r/(4\gamma)$); and for $K > K_c$ the nonzero stationary solution is unique and fully locked, with $r(K)$ solving

$$
r = \frac{1}{2}\sqrt{1 - \Big(\frac{\gamma}{K r}\Big)^2} + \frac{K r}{2\gamma} \arcsin\Big(\frac{\gamma}{K r}\Big), \qquad \lim_{K \downarrow K_c} r(K) = \frac{\pi}{4} ,
$$

and $r(K)$ increasing to $1$ as $K \to \infty$. Thus the order parameter jumps from $0$ to the right-hand limit $\pi/4$, the fully locked endpoint, at $K_c$, and the transition is first order; the finite-size scaling near $K_c$ is also derived.

## Depends on

None.

## Proof depends on

- [Mean-field Kuramoto self-consistency equation](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-self-consistency-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Self-consistency equation for a uniform frequency density.
2. The fully locked branch and the jump of r to pi/4 at K_c.
3. Finite-size scaling near K_c.

## Sources

- [D. Pazo, *Thermodynamic limit of the first-order phase transition in the Kuramoto model*, Phys. Rev. E 72 (2005), 046211](https://doi.org/10.1103/PhysRevE.72.046211)
