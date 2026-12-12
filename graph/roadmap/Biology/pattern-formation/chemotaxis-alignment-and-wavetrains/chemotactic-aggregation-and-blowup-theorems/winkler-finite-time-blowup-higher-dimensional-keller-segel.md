# Winkler's finite-time blow-up theorem for the higher-dimensional fully parabolic Keller-Segel system

In balls of dimension at least three, the fully parabolic Keller–Segel system has radially symmetric solutions that blow up in finite time for every prescribed mass, however small.

Let $n \ge 3$, $R > 0$, $\Omega = B_R(0) \subset \mathbb{R}^n$, and consider $u_t = \Delta u - \nabla\cdot(u\nabla v)$, $v_t = \Delta v - v + u$ in $\Omega \times (0, T)$ with $\partial_\nu u = \partial_\nu v = 0$ and smooth radially symmetric initial data $u_0, v_0 \ge 0$.

**Theorem (Winkler 2013).** Under the hypotheses above, for every $m > 0$ there exist smooth radially symmetric nonnegative initial data with $\int_\Omega u_0 = m$ whose classical solution has maximal existence time $T_{\max} < \infty$ and

$$
\limsup_{t \nearrow T_{\max}} \lVert u(t) \rVert_{L^\infty(\Omega)} = \infty .
$$

The proof derives, for radial solutions with sufficiently negative energy, a superlinear differential inequality for the energy that forces it to $-\infty$ in finite time. In contrast with the planar case, no mass threshold protects global existence when $n \ge 3$.

## Depends on

None.

## Proof depends on

- [Riccati Blowup Bound](../../../../Analysis/not-yet-classified/lt-neg-one-div-of-deriv-le-neg-sq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Radial reformulation and the Lyapunov functional of the system
2. Functional inequality relating energy and dissipation for radial functions of low energy
3. Construction of initial data of given mass with sufficiently negative energy and finite-time blow-up

## Sources

- [M. Winkler, *Finite-time blow-up in the higher-dimensional parabolic–parabolic Keller–Segel system*, J. Math. Pures Appl. 100 (2013), 748-767](https://doi.org/10.1016/j.matpur.2013.01.020)
