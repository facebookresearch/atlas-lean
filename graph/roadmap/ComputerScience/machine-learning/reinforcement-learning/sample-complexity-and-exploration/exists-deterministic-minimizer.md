# A deterministic adversary attains the guaranteed value in a fixed-sum stochastic game

Let
$G$ be a fixed-sum stochastic game with finitely many states and finitely many agent and adversary
actions, of which the adversary has at least one. For every start state $s$, agent policy $\pi$
and horizon $T \ge 1$, some deterministic adversary policy $\rho$, one whose distribution after
every history is a point mass, minimizes the $T$-step value: $U(s, \pi, \rho, T) \le
U(s, \pi, \rho', T)$ for every adversary policy $\rho'$. So the guaranteed value $U(s, \pi, T)$,
the infimum of these values, is the minimum $U(s, \pi, \rho, T)$. The proof is backward induction
on the adversary's actions over the remaining steps.

## Sources

- Brafman and Tennenholtz (2002), p. 217, writes the guaranteed value as a minimum over the adversary's policies; the source does not show that the minimum is attained.
