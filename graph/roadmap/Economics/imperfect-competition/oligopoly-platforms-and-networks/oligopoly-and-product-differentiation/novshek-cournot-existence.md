# Novshek existence of Cournot equilibrium

Novshek's theorem gives a classical sufficient condition for a pure Cournot equilibrium with general demand: each firm's marginal revenue must fall when rivals' total output rises. No concavity of demand, convexity of costs or symmetry of firms is required.

**Setting.** Consider the $n$-firm Cournot game. Assume there is $\bar Q>0$ with $P(Q)=0$ for $Q\ge\bar Q$, $P$ continuous on $[0,\infty)$, and $P$ twice continuously differentiable with $P'<0$ on $[0,\bar Q)$. Each cost $C_i$ is nondecreasing and lower semicontinuous.

**Theorem (Novshek 1985).** If

$$
P'(Q)+Q\,P''(Q)\le 0\qquad\text{for all }Q\in[0,\bar Q),
$$

then the Cournot game has a pure-strategy Cournot equilibrium.

The condition is equivalent to $P'(q+Q_{-i})+qP''(q+Q_{-i})\le 0$ whenever $q+Q_{-i}<\bar Q$, that is, marginal revenue is nonincreasing in rivals' aggregate output.

## Expansion

- Restrict each strategy set to $[0,\bar Q]$: any output above $\bar Q$ is weakly dominated by zero. Use decreasing differences for the capped payoff, and the monotonicity of extremal best replies, allowing ties on the zero-demand branch.
- Pass to the aggregate: for each total $Q$, collect outputs $q_i$ that are best responses to $Q-q_i$; the resulting backward reply correspondence has only downward jumps in $Q$.
- Apply a one-dimensional intermediate-value argument to the aggregate backward reply to find $Q^*$ equal to the sum of compatible best responses.
- Lower semicontinuity of costs gives existence of maximizers and closes the argument.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Novshek (1985), On the Existence of Cournot Equilibrium, Review of Economic Studies 52](https://doi.org/10.2307/2297471)
