# Aghion–Tirole formal versus real authority

Delegating formal authority to an agent raises the agent's incentive to gather information and lowers the principal's, at the cost of the principal's loss of control; the principal delegates exactly when gained initiative outweighs lost control.

**Setting.** Use the [authority-allocation game](authority-allocation-game.md). If informed, each player can identify its preferred project; the principal gets $B>0$ from its own preferred project and $\alpha B$ from the agent's, the agent gets $b>0$ from its own and $\beta b$ from the principal's, with congruence parameters $\alpha,\beta\in(0,1]$. Efforts $E$ (principal) and $e$ (agent) cost $g_P(E)$ and $g_A(e)$, convex with $g(0)=g'(0)=0$ and $g'(1)=\infty$. Under principal authority, expected payoffs are

$$
u_P=EB+(1-E)e\alpha B-g_P(E),\qquad u_A=E\beta b+(1-E)eb-g_A(e),
$$

and under delegation they are $u_P=e\alpha B+(1-e)EB-g_P(E)$ and $u_A=eb+(1-e)E\beta b-g_A(e)$.

**Theorem (Aghion and Tirole 1997).** (i) For every effort of the other player, delegation weakly raises the agent's marginal return to effort, from $(1-E)b$ to $(1-\beta E)b$, and weakly lowers the principal's, from $(1-\alpha e)B$ to $(1-e)B$. (ii) Under principal authority the agent holds real authority with probability $(1-E)e$. (iii) The principal prefers delegation iff its equilibrium payoff under delegation exceeds that under its own authority, which holds when $\alpha$ is high (little loss of control) or the agent's initiative response is large.

## Expansion

- Derive best responses from the first-order conditions under each regime.
- Compare marginal returns pointwise using $\alpha,\beta\le1$.
- Under uniqueness of equilibrium efforts, compare the principal's payoffs to obtain the delegation criterion.

## Depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Proof depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Sources

- [Aghion and Tirole (1997), Formal and Real Authority in Organizations, Journal of Political Economy 105](https://doi.org/10.1086/262063)
