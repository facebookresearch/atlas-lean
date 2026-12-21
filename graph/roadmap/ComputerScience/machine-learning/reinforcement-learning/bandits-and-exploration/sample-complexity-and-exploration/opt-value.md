# Optimal guaranteed return among mixing policies in a fixed-sum stochastic game

Let $G$
be a fixed-sum stochastic game with finitely many states, agent actions and adversary actions. For
$\varepsilon \in \mathbb{R}$, $T \ge 1$ and a start state $s$, the optimal return
$\mathrm{Opt}(\Pi(\varepsilon, T))$ from $s$ is the supremum of the guaranteed $T$-step values
$U(s, \pi, T)$ (`guaranteedValue`) over the agent policies $\pi \in \Pi(\varepsilon, T)$, the set
`mixingPolicies` (`⨆` in `ℝ`, which is $0$ when $\Pi(\varepsilon, T)$ is empty).

## Sources

- Brafman and Tennenholtz (2002), Section 2.2, p. 217, which writes $\mathrm{Opt}(\Pi(\varepsilon, T))$ for the optimal expected $T$-step undiscounted average return from among the policies in $\Pi(\varepsilon, T)$ and leaves the start state unspecified; reading it as the supremum of the guaranteed values from a given start state, with the value $0$ on an empty set, is a convention of this definition.
