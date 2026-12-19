# Frankel aligned delegation

With many independent decisions and unknown state-independent agent biases, budget mechanisms that fix the collection of actions taken are max-min optimal and approach the first best as the number of decisions grows.

**Setting.** There are $N\ge1$ decisions with states $\theta_1,\dots,\theta_N$ i.i.d. with distribution $F$ on a compact interval, observed by the agent. Actions lie in a fixed nonempty compact interval. The principal's payoff is $\sum_iU(a_i,\theta_i)$ with $U$ jointly continuous and strictly supermodular in $(a,\theta)$; use a measurable monotone selection of first-best actions when defining the quantile budget. The agent's payoff is $\sum_i\big(U(a_i,\theta_i)+C(a_i)\big)$ for a bias function $C$ unknown to the principal, who evaluates mechanisms by their worst case over all bounded $C$. A budget mechanism fixes a multiset of $N$ actions and lets the agent assign them to decisions.

**Theorem (Frankel 2014).**

1. Under a budget mechanism the bias term $\sum_iC(a_i)$ is fixed, so every agent type assigns actions to maximize the principal's payoff given the budget, assortatively in the states.
2. For each $N$, a suitably chosen budget mechanism is max-min optimal among all mechanisms.
3. With the budget given by the quantiles of the principal's ideal actions under $F$, the max-min expected payoff per decision converges to the first-best expected payoff per decision as $N\to\infty$.

## Expansion

- Item 1 follows because the bias sum depends only on the multiset, and supermodularity makes assortative assignment optimal.
- For item 2, show any mechanism is weakly dominated in the worst case by a budget mechanism, since extreme biases can push the agent toward any feasible action profile.
- For item 3, apply the Glivenko–Cantelli theorem to the empirical distribution of states matched to the quantile budget.

## Depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Proof depends on

None.

## Sources

- [Frankel (2014), Aligned Delegation, American Economic Review 104, 66–83](https://doi.org/10.1257/aer.104.1.66)
