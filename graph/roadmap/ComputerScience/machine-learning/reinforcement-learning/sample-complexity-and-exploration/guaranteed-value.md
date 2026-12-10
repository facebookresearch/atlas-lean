# Guaranteed T-step value in a fixed-sum stochastic game

Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. For a start state
$s$, an agent policy $\pi$ and a horizon $T \ge 1$, the value that $\pi$ guarantees in $T$ steps
from $s$ is $U(s, \pi, T) = \inf_\rho U(s, \pi, \rho, T)$, the infimum of the $T$-step values
`averageValue` over all adversary policies $\rho$ (`⨅` in `ℝ`, which is $0$ for an empty
family).

## Sources

- Brafman and Tennenholtz (2002), p. 217, which writes this infimum as a minimum.
