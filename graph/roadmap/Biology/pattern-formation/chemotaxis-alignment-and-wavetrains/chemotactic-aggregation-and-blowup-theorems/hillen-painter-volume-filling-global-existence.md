# Hillen-Painter theorem on global existence for chemotaxis with volume filling (prevention of overcrowding)

Chemotaxis models with volume filling, in which the cell flux vanishes at a maximal density $\bar u$, have global classical solutions with $0 \le u \le \bar u$, so overcrowding prevents chemotactic blow-up.

Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary, $D, \mu > 0$, $\bar u > 0$, and consider $u_t = \nabla\cdot\left( D\nabla u - u q(u)\chi(v)\nabla v \right)$, $v_t = \mu\Delta v + g(u, v)$ with Neumann data, where $q \in C^1([0, \bar u])$, $q > 0$ on $[0, \bar u)$, $q(\bar u) = 0$, $\chi \in C^1([0, \infty))$, and $g \in C^1$ satisfies $g(u, 0) \ge 0$ and $\lvert g(u, v)\rvert \le C(1 + v)$ for $u \in [0, \bar u]$, $v \ge 0$. Let $u_0, v_0$ be smooth with $0 \le u_0 \le \bar u$ and $v_0 \ge 0$.

**Theorem (Hillen–Painter 2001).** Under the hypotheses above there is a unique global classical solution, and for all $t \ge 0$

$$
0 \le u(t, x) \le \bar u, \qquad v(t, x) \ge 0 \qquad (x \in \overline{\Omega}) .
$$

The order interval $[0, \bar u]$ is invariant by the maximum principle because the chemotactic flux vanishes at $u = \bar u$, and the linear growth of $g$ keeps $v$ bounded on finite time intervals.

## Depends on

None.

## Proof depends on

- [Analytic semigroup generation by smooth uniformly elliptic Dirichlet operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/elliptic-operator-generates-analytic-semigroup.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Volume-filling derivation from a random walk with squeezing probability
2. Invariance of the order interval for u and positivity of v by maximum principles
3. Local existence by semigroup theory and continuation to global classical solutions

## Sources

- [T. Hillen and K. Painter, *Global Existence for a Parabolic Chemotaxis Model with Prevention of Overcrowding*, Adv. in Appl. Math. 26 (2001), 280-301](https://doi.org/10.1006/aama.2001.0721)
