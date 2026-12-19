# Amador–Werning–Angeletos commitment versus flexibility

For a present-biased agent with private taste shocks, the optimal consumption–saving commitment is a minimum-savings rule, a form of threshold delegation, whenever a monotonicity condition on the shock distribution holds.

**Setting.** Income $y>0$ is split into consumption $c\ge0$ and savings $k\ge0$, $c+k\le y$. A taste shock $\theta\in\Theta=[\underline{\theta},\overline{\theta}]$, $\underline{\theta}>0$, has a continuously differentiable distribution $F$ with density $f>0$ and is privately observed by the agent. The ex ante self's payoff is $\theta U(c)+W(k)$ and the agent's is $\theta U(c)+\beta W(k)$, with $\beta\in(0,1)$ and $U,W$ strictly increasing, strictly concave and continuously differentiable. A budget set is a closed subset of feasible pairs from which the agent chooses.

**Theorem (Amador, Werning and Angeletos 2006).** If

$$
G(\theta)=F(\theta)+(1-\beta)\,\theta f(\theta)\quad\text{is nondecreasing on }\Theta,
$$

then an optimal budget set is a minimum-savings rule $\{(c,k):c+k\le y,\ k\ge k^*\}$: there is $\theta^*\in\Theta$ such that types $\theta<\theta^*$ choose their own preferred allocation and types $\theta\ge\theta^*$ all save exactly $k^*$.

## Expansion

- Recast the problem as delegation of consumption with an envelope condition from the agent's taste shock.
- Construct a Lagrangian with a nonnegative multiplier for the monotonicity constraint, nonnegative because $G$ is nondecreasing.
- Verify that the minimum-savings allocation maximizes the Lagrangian and satisfies the constraints.

## Depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Proof depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Sources

- [Amador, Werning and Angeletos (2006), Commitment vs. Flexibility, Econometrica 74, 365–396](https://doi.org/10.1111/j.1468-0262.2006.00666.x)
