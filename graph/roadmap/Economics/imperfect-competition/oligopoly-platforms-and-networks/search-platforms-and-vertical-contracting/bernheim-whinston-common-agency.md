# Bernheim-Whinston common marketing agency

Competing producers that delegate pricing or marketing to a common agent through incentive contracts can induce the agent to act as a joint monopolist, so common agency serves as a device for implementing the collusive outcome.

**Setting.** Producers $j=1,\dots,J$ with $J\ge 2$ sell substitute products through a single common agent who chooses an action $a$ in a compact set, such as retail prices or marketing effort. Producer $j$ earns gross profit $\Pi_j(a)$ and the agent bears cost $C(a)$; all are continuous. Each producer simultaneously offers the agent a nonnegative upper semicontinuous payment schedule $T_j(a)\ge0$, so that the agent has a best action (without a sign restriction a producer could lower its schedule by a constant, leave the action unchanged and gain); the agent then chooses $a$ to maximize $\sum_jT_j(a)-C(a)$.

**Theorem (Bernheim and Whinston 1985).** There exist equilibria in which the agent chooses

$$
a^*\in\arg\max_{a}\Big(\sum_{j=1}^J\Pi_j(a)-C(a)\Big),
$$

the action maximizing the joint profit of producers and agent; in particular, when the agent sets retail prices, it sets the joint-monopoly prices. Such outcomes arise in every truthful equilibrium, that is, one in which each schedule is $T_j(a)=\max\{\Pi_j(a)-u_j,0\}$, where $u_j$ is the payoff $\Pi_j-T_j$ that producer $j$ realizes at the chosen action.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Consider the schedules $T_j(a)=\max\{\Pi_j(a)-u_j,0\}$, which reflect each producer's marginal valuation of the actions with $\Pi_j(a)>u_j$. For a set $S$ of producers let $W(S)=\max_a\big(\sum_{j\in S}\Pi_j(a)-C(a)\big)$, and let $P$ be the set of all producers. Choose the utility levels $u_j$ to maximize $\sum_{j\in P}u_j$ subject to $\sum_{j\in K}u_j\le W(P)-W(P\setminus K)$ for every $K\subseteq P$. The maximum exists, and every producer belongs to a set $K$ whose constraint binds.
- Given these schedules, the agent can reach at most $\max_{S\subseteq P}\big(W(S)-\sum_{j\in S}u_j\big)$, which the constraints make equal to $W(P)-\sum_{j\in P}u_j$. It reaches this at $a^*$, where its objective is joint profit minus $\sum_{j\in P}u_j$ and producer $j$ realizes $u_j$; choose $a^*$ in a tie. By the binding constraints it can reach the same payoff without the offer of any one producer.
- Verify that at these levels each schedule is a best response. With another offer producer $j$ cannot reduce the agent below its payoff without $j$'s offer, and cannot raise the joint payoff of itself and the agent, which is at most the agent's payoff plus $u_j$ because $\Pi_j(a)\le T_j(a)+u_j$ at every action. Schedules of this form with arbitrary $u_j$ need not be best responses: with one action, $C=0$, $\Pi_j=1$ and $u_j=0$ a producer can cut its payment to $0$.
- In any truthful equilibrium the agent's objective is at least joint profit minus $\sum_{j\in P}u_j$ at every action, with equality at the chosen one, so the chosen action maximizes joint profit. This needs the $u_j$ to be the realized payoffs: with two producers, two actions of cost $0$ and $\frac32$, profits $0$ and $1$ for each producer, and $u_1=u_2=1$, all offers are zero, no producer gains by another offer, and the agent takes the inefficient action of cost $0$.
- Hence joint-profit maximization, which internalizes competition among the producers, is an equilibrium outcome.

## Sources

- B. Douglas Bernheim and Michael D. Whinston, Common marketing agency as a device for facilitating collusion, RAND Journal of Economics 16(2) (1985), 269-281: [doi:10.2307/2555414](https://doi.org/10.2307/2555414)
