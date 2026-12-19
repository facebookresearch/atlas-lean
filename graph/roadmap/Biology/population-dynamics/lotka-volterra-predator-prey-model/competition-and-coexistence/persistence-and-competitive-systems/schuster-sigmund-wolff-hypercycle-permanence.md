# Schuster-Sigmund-Wolff permanence of the hypercycle

The elementary hypercycle is permanent for every number of members and all positive catalytic rates: a compact set in the interior of the simplex attracts every interior orbit, so no member dies out.

Let $n \ge 2$, $k_1, \dots, k_n > 0$, indices taken mod $n$ (so $x_0 = x_n$), and consider on the simplex $S_n = \{x \in \mathbb{R}^n_+ : \sum_ix_i = 1\}$ the elementary hypercycle $\dot x_i = x_i\bigl(k_ix_{i-1} - \Phi(x)\bigr)$ with $\Phi(x) = \sum_{j=1}^nk_jx_jx_{j-1}$, which keeps $S_n$, its interior and its faces invariant.

**Theorem (Schuster, Sigmund and Wolff, 1979; Hofbauer and Sigmund, 1998).** The hypercycle is permanent: there is $\delta > 0$, depending only on $n$ and $k$, such that every solution with $x(0)$ in the interior of $S_n$ satisfies $\liminf_{t \to \infty}x_i(t) \ge \delta$ for all $i$. The proof uses the average Lyapunov function $P(x) = x_1x_2\cdots x_n$, which vanishes exactly on the boundary; in the interior $\dot P/P = \psi(x)$, where the continuous function on all of $S_n$

$$
\psi(x) = \sum_{i=1}^nk_ix_{i-1} - n\,\Phi(x)
$$

is its continuous extension to the boundary; the time average of $\psi$ along every orbit in the boundary of $S_n$ is eventually positive, which makes the boundary a repeller. Permanence holds for every $n$, independently of the stability of the interior equilibrium.

## Depends on

None.

## Proof depends on

- [Average Lyapunov function permanence criterion](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/permanence-and-coexistence/average-lyapunov-permanence-criterion.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The elementary hypercycle equations on the simplex and invariance of faces.
2. The average Lyapunov function P and the sign of the time average of its logarithmic derivative on boundary orbits.
3. Permanence by the average-Lyapunov criterion, and the unique interior equilibrium.

## Sources

- [P. Schuster, K. Sigmund and R. Wolff, *Dynamical systems under constant organization III: cooperative and competitive behavior of hypercycles*, J. Differential Equations 32 (1979), 357-368](https://doi.org/10.1016/0022-0396%2879%2990039-1)
- [J. Hofbauer and K. Sigmund, Evolutionary Games and Population Dynamics, Cambridge University Press, 1998, Chapter 12](https://doi.org/10.1017/CBO9781139173179)
