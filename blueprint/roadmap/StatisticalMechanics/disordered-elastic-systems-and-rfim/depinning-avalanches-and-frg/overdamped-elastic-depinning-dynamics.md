# Overdamped elastic interface depinning dynamics

Overdamped zero-temperature depinning dynamics evolves a scalar elastic interface $u(x, t)$ under convex elastic restoring forces, a quenched random pinning force $F(x, u)$, and a uniform driving force $f$.

Let $d \ge 1$, let $\Lambda \subset \mathbb{Z}^d$ be a finite nonempty lattice domain (with periodic or fixed boundary conditions), and fix viscosity $\eta > 0$ and nonnegative symmetric elastic couplings $J_{xy} = J_{yx} \ge 0$ for $x \neq y \in \Lambda$ (in the nearest-neighbor harmonic case, $J_{xy} = \kappa > 0$ for $\|x - y\|_1 = 1$ and $0$ otherwise). Let $F : \Lambda \times \mathbb{R} \to \mathbb{R}$ be a quenched pinning force field such that $u \mapsto F(x, u)$ is globally Lipschitz on $\mathbb{R}$ for every $x \in \Lambda$ (ensuring global well-posedness of the ODE system), and let $f : [0, \infty) \to \mathbb{R}$ be a continuous external driving force.

**Definition.** The *overdamped elastic depinning equation* for the interface height $u : \Lambda \times [0, \infty) \to \mathbb{R}$ is the cooperative ODE system

$$
\eta\, \frac{d u_x}{dt}(t) = \sum_{y \in \Lambda} J_{xy}\bigl(u_y(t) - u_x(t)\bigr) + F\bigl(x, u_x(t)\bigr) + f(t), \qquad x \in \Lambda,\ t \ge 0,
$$

starting from an initial configuration $u(0) = u^{(0)} \in \mathbb{R}^\Lambda$. In the *parabolic-well (quasi-static) driving* variant with confining curvature $m^2 > 0$ and driving center $w(t) \in \mathbb{R}$, the uniform drive $f(t)$ is replaced by $m^2(w(t) - u_x(t))$.

A configuration $u^* \in \mathbb{R}^\Lambda$ is a *pinned (metastable) equilibrium* at constant drive $f$ if the total force vanishes at every site:

$$
\sum_{y \in \Lambda} J_{xy}(u^*_y - u^*_x) + F(x, u^*_x) + f = 0 \qquad \text{for all } x \in \Lambda.
$$

Because $J_{xy} \ge 0$ for $x \neq y$, the right-hand side is *quasimonotone (cooperative)*: increasing $u_y$ for $y \neq x$ never decreases the force on site $x$.

## Depends on

- [Disordered elastic manifold Hamiltonian](../elastic-interfaces-and-imry-ma/disordered-elastic-manifold-hamiltonian.md): harmonic elastic coupling and quenched pinning potential $V(x, u)$ with $F = -\partial_u V$

## Proof depends on

None.

## Sources

- A. A. Middleton, "Asymptotic uniqueness of the sliding state for charge-density waves", *Physical Review Letters* 68 (1992), 670–673, Eq. (1)–(3), [doi:10.1103/PhysRevLett.68.670](https://doi.org/10.1103/PhysRevLett.68.670).
- O. Narayan and D. S. Fisher, "Threshold critical dynamics of driven interfaces in random media", *Physical Review B* 48 (1993), 7030–7042, §II, [doi:10.1103/PhysRevB.48.7030](https://doi.org/10.1103/PhysRevB.48.7030).
