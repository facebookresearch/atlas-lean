# The best sustainable mechanism solves the direct-mechanism program

In the [political game](payoffs-and-equilibrium-in-the-political-game.md) under Assumptions 1–3, call an *allocation* a sequence of consumption and
labour functions $c_t, l_t$ of type histories $\theta^t \in \Theta^t$, with values in $\mathbb{R}_+$ and $[0, \bar l]$, capital stocks $K_{t+1}$ and politician rents $x_t \ge 0$; write
$L_t = \int l_t(\theta^t)\,dG^t(\theta^t)$ and $C_t = \int c_t(\theta^t)\,dG^t(\theta^t)$, with $G^t$ the distribution of type histories of [the dynamic Mirrlees economy](../dynamic-mirrlees-taxation-under-political-economy/dynamic-mirrlees-economy.md).
Consider the conditions

1. (resource) $K_{t+1} = F(K_t, L_t) - C_t - x_t \ge 0$ for every $t$, from the given $K_0 > 0$;
2. (incentives) in the direct mechanism that assigns $(c_t(\theta^t), l_t(\theta^t))$ to the report history $\theta^t$ and zero labour and consumption at every
   date from the first null report on, reporting truthfully maximizes every individual's expected utility, from every date and type history,
   over all reporting strategies; in particular the source's (12) (no gain from any sequence of false reports) and (13) (no gain from the null
   message forever) hold;
3. (sustainability) $\sum_{s \ge 0} \delta^s v(x_{t+s}) \ge v(F(K_t, L_t))$ for every $t$.

Then an allocation is the equilibrium allocation and rents of a sustainable mechanism if and only if it satisfies 1–3. Consequently a best
sustainable mechanism has the allocation of a solution of the program (MAX1), with the incentive condition 2 as stated here: maximize the citizens' ex ante expected utility

$$\mathbb{E}\big[\sum_t \beta^t u(c_t(\theta^{i,t}), l_t(\theta^{i,t}) \mid \theta^i_t)\big]$$

subject to 1–3; and conversely every solution of (MAX1) is the allocation of a best sustainable mechanism.

## Proof

*Only if.* Given a sustainable mechanism, [truthful revelation along the equilibrium path](../dynamic-mirrlees-taxation-under-political-economy/truthful-revelation-along-the-equilibrium-path.md) gives equilibrium strategy profiles with direct
submechanisms and truthful reporting along the path and the same allocation and rents. Condition 1 holds because the submechanisms are
feasible. Condition 2 holds because truthful reporting is a best response on the path, every reporting strategy is available in the direct
mechanism, and a single individual's reports do not change aggregates or the public history. Condition 3 is the converse part of
[sustainable plans are characterized by the no-expropriation constraint](sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md).

*If.* Given an allocation satisfying 1–3, let $M_t$ be the direct submechanism of condition 2 and $x$ the rents. By condition 1 each $M_t$ is
feasible, that is, it satisfies the period resource constraint when all individuals report truthfully (reports off the path need not), and when all individuals report truthfully aggregate labour and consumption are $L_t$ and $C_t$, since there is no aggregate
uncertainty. Condition 2 is condition 1 of the characterization and condition 3 is its condition 2, so the characterization gives an
equilibrium supporting $M$ with rents $x$ in which the allocation is the given one.

*Programs.* The two directions show that the allocations of sustainable mechanisms are exactly the allocations satisfying 1–3, and the
citizens' ex ante expected utility depends only on the allocation; so maximizing it over sustainable mechanisms and over allocations satisfying
1–3 are the same problem.

## Depends on

- [Payoffs and equilibrium in the political game](payoffs-and-equilibrium-in-the-political-game.md)
- [The dynamic Mirrlees economy](../dynamic-mirrlees-taxation-under-political-economy/dynamic-mirrlees-economy.md)

## Proof depends on

- [Truthful revelation along the equilibrium path](../dynamic-mirrlees-taxation-under-political-economy/truthful-revelation-along-the-equilibrium-path.md)
- [Sustainable plans are characterized by the no-expropriation constraint](sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.2, Theorem 2, program (MAX1) with constraints (10)–(14), and its proof. The incentive constraint is stated as
  optimality of truthful reporting against every reporting strategy of the direct mechanism, which contains the source's (12) and (13); the
  nonnegativity of capital, part of feasibility, is stated with the resource constraint.
