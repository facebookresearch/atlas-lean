# Sophisticated consistent plan

A sophisticated consistent plan treats a decision maker with changing tastes as a sequence of selves and requires every self to choose optimally given correct forecasts of how all later selves will act; it is a subgame-perfect equilibrium of the intrapersonal game.

**Setting.** Let the dates be $t=1,\dots,T$ with $T\le\infty$. A history $h_t\in H_t$ records past actions; $A_t(h_t)\neq\emptyset$ is the set of feasible actions of self $t$ at $h_t$. Self $t$ ranks continuation paths $(a_t,a_{t+1},\dots)$ by a utility $U_t$. A strategy profile is $\sigma=(\sigma_t)_{t}$ with $\sigma_t(h_t)\in A_t(h_t)$; write $\pi^{\sigma}_{t+1}(h_t,a)$ for the path generated from date $t+1$ when later selves follow $\sigma$ after $h_t$ and $a$.

**Definition (Sophisticated consistent plan).** The profile $\sigma$ is a sophisticated consistent plan if for every date $t$ and every history $h_t\in H_t$

$$
\sigma_t(h_t)\in\arg\max_{a\in A_t(h_t)}U_t\bigl(a,\pi^{\sigma}_{t+1}(h_t,a)\bigr).
$$

**Conventions.** Optimality is required at every history, including histories off the realized path. Ties may be broken by any selection. With $T<\infty$ and finite action sets such a plan exists by backward induction; with continuous actions or $T=\infty$ existence can fail. A naive agent instead plans as if later selves shared the current $U_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Strotz (1955), Myopia and Inconsistency in Dynamic Utility Maximization, Review of Economic Studies 23](https://doi.org/10.2307/2295722)
- [Pollak (1968), Consistent Planning, Review of Economic Studies 35](https://doi.org/10.2307/2296548)
