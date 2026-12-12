# Che–Yoo optimal incentives for teams

When agents interact repeatedly and observe each other's effort, joint performance evaluation lets them punish a shirking partner, so for patient agents it implements effort more cheaply than any static scheme, including relative evaluation.

**Setting.** Two risk-neutral agents with limited liability choose $e_i\in\{0,1\}$ each period at cost $ce_i$, $c>0$. Outputs $x_i\in\{0,1\}$ are conditionally independent with $\Pr(x_i=1)=p_{e_i}$, $0<p_0<p_1<1$. Agents observe each other's effort; the principal observes outputs and commits to a stationary contract $w(x_i,x_j)\ge0$. Play is repeated with discount factor $\delta\in(0,1)$. Joint performance evaluation (JPE) pays $w(1,1)=w>0$ and zero otherwise.

**Theorem (Che and Yoo 2001).**

1. In the one-shot game, every contract making both working a Nash equilibrium has expected wage at least $p_1c/(p_1-p_0)$ per agent.
2. Under JPE with grim reversion to mutual shirking, both working in every period is a subgame-perfect outcome iff

$$
\frac{p_1^2w-c}{1-\delta}\ge p_0p_1w+\frac{\delta p_0^2w}{1-\delta},
$$

and mutual shirking is a stage equilibrium. As $\delta\to1$ the minimal expected JPE wage tends to $p_1^2c/(p_1^2-p_0^2)$, strictly below $p_1c/(p_1-p_0)$; Che and Yoo show JPE is the optimal stationary contract for $\delta$ close to one.

## Expansion

- Part 1: the incentive constraint and $w\ge0$ bound $p_1w(1,1)+(1-p_1)w(1,0)$ below by $c/(p_1-p_0)$.
- Part 2: compare cooperation with a one-period deviation followed by mutual shirking, and check $p_0(p_1-p_0)w<c$ at the limit wage.
- Optimality: show any stationary contract's peer-sanction power is bounded by that of JPE when $\delta$ is near one.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Che and Yoo (2001), Optimal Incentives for Teams, American Economic Review 91](https://doi.org/10.1257/aer.91.3.525)
