# Long-run guaranteed value in a fixed-sum stochastic game

Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. For a start state
$s$ and an agent policy $\pi$, the long-run value of $\pi$ from $s$ is the lower limit
$U(s, \pi) = \liminf_{T \to \infty} U(s, \pi, T)$ of the guaranteed $T$-step values
`guaranteedValue` over the horizons $T \ge 1$ (`Filter.liminf` along `atTop`).

## Sources

- Brafman and Tennenholtz (2002), p. 217.
