# Spear–Srivastava recursive repeated moral hazard

In infinite-horizon repeated moral hazard with discounting, the optimal long-term contract has a recursive form in which the agent's promised utility is the only state variable, and the principal's value satisfies a Bellman equation.

**Setting.** The repeated moral-hazard model of the linked definition, with $\mathcal{W}$ the set of promised utilities delivered by some incentive-compatible contract and $V:\mathcal{W}\to\mathbb{R}$ the principal's value.

**Theorem (Spear and Srivastava 1987).** $\mathcal{W}$ is a nonempty compact interval, $V$ is upper semicontinuous, and for every $w\in\mathcal{W}$

$$
V(w)=\max_{a,\,c(\cdot),\,w'(\cdot)}\sum_{y\in Y}p(y\mid a)\big[(1-\beta)(y-c(y))+\beta V(w'(y))\big]
$$

over $a\in A$, $c:Y\to C$ and $w':Y\to\mathcal{W}$ subject to promise keeping

$$
\sum_{y}p(y\mid a)\big[(1-\beta)u(c(y))+\beta w'(y)\big]-(1-\beta)\psi(a)=w
$$

and the one-shot incentive constraints for every $a'\in A$. Policies attaining the maximum generate an optimal contract from any initial $w$, and every optimal contract satisfies the equation along every history.

## Expansion

- Decompose any incentive-compatible contract into first-period terms and continuation contracts whose values lie in $\mathcal{W}$.
- Show $\mathcal{W}$ is the largest bounded self-generating set, compact by continuity and compactness of $C$.
- Prove upper semicontinuity of $V$ so the maximum is attained, then verify the recursive policy is optimal by iterating the equation.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Sources

- [Spear and Srivastava (1987), On Repeated Moral Hazard with Discounting, Review of Economic Studies 54, 599–617](https://doi.org/10.2307/2297484)
