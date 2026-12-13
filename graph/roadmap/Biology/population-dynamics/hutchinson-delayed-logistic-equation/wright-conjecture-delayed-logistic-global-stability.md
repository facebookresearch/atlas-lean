# Wright's conjecture on global stability of the delayed logistic equation

This node covers E. M. Wright's conjecture (1955) for Hutchinson's delayed logistic equation and its proof, completed by J. B. van den Berg and J. Jaquette (2018). After shifting and rescaling $y(t) = N(t)/K - 1$, Hutchinson's delayed logistic equation becomes Wright's equation:

$$
y'(t) = -\alpha\, y(t - 1)\bigl(1 + y(t)\bigr), \qquad \alpha > 0.
$$

Equivalently, $x = \log(1 + y)$ solves $x'(t) = -\alpha\,\bigl(e^{x(t - 1)} - 1\bigr)$, the form of [Solution of Wright's equation](is-wright-solution.md) with $r = \alpha$ and $\tau = 1$.

Wright proved that every solution with $y(0) > -1$ tends to $0$ for all $\alpha \in (0, 3/2]$ (and linearized stability holds for all $\alpha < \pi/2$, with a supercritical Hopf bifurcation producing slowly oscillating periodic solutions at $\alpha = \pi/2$), conjecturing that $y \equiv 0$ is globally attracting for the entire range $\alpha \in (0, \pi/2]$. B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier (2014) gave a computer-assisted proof of global attractivity for $\alpha \in [1.5, 1.5706]$. Van den Berg and Jaquette (2018) covered the remaining neighbourhood of the Hopf point, $\alpha \in [1.5706, \pi/2]$, by a computer-assisted analysis of the Hopf bifurcation showing that Wright's equation has no nontrivial slowly oscillating periodic solutions there. Together these establish that $y \equiv 0$ is the global attractor for every $\alpha \in (0, \pi/2]$.

## Depends on

- [Solution of Wright's equation](is-wright-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduction of Wright's conjecture (via the global attractor and slowly oscillating periodic solutions of Jones/Walther) to non-existence of slowly oscillating periodic orbits on $(3/2, \pi/2]$.
2. Wright's classical bound establishing global attraction for $\alpha \in (0, 3/2]$.
3. Computer-assisted exclusion of slowly oscillating periodic orbits: on $[1.5, 1.5706]$ (Bánhelyi, Csendes, Krisztin and Neumaier, 2014), and on the neighbourhood $[1.5706, \pi/2]$ of the Hopf point, through local uniqueness and strict supercriticality of the Hopf bifurcation branch (van den Berg and Jaquette, 2018).

## Sources

- J. B. van den Berg and J. Jaquette, "A proof of Wright's conjecture", *Journal of Differential Equations* 264 (2018), 7412–7462.
- B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier, "Global attractivity of the zero solution for Wright's equation", *SIAM Journal on Applied Dynamical Systems* 13 (2014), 537–563. <https://doi.org/10.1137/120904226>
- E. M. Wright, "A non-linear difference-differential equation", *Journal für die reine und angewandte Mathematik* 194 (1955), 66–87.
