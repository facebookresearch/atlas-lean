# In a linear coal-and-sequestration economy no emission tax brings emissions below the maximum except one knife-edge rate

Consider the source's Example 4, an [emission tax production economy](emission-tax-production-economies-and-emission-tax-equilibrium.md) with three commodities, CO₂, coal and electricity, in that order. CO₂ is the regulated commodity ($k = 1$).

- A single agent has consumption set $\{0\} \times \mathbb{R}^2_{\ge 0}$, endowment $e = (0, 1, 0)$, and an own-consumption preference that is strictly increasing in electricity and indifferent to coal (utility $u(x) = x_{\text{el}}$). The negative externality of total CO₂ emissions does not affect the agent's choice.
- Firm 1 burns coal: $Y_1 = \{(r, -r, r) : r \ge 0\}$. Firm 2 sequesters CO₂ using electricity: $Y_2 = \{(-2r, 0, -r) : r \ge 0\}$. The agent owns both firms.
- The compliance region is $V = \mathbb{R}_{\le 0} \times \{0\}^2$, the tax rate is $t \ge 0$, and the whole rebate goes to the agent ($\lambda = 1$).

Total net CO₂ emissions at production $(r_1, r_2)$ are $C = r_1 - 2r_2$.

**Theorem.**

1. A $V$-compliant emission tax equilibrium exists if and only if $t \le 1/4$.
2. If $t < 1/4$, every equilibrium has $C = 1$, the largest possible emissions.
3. If $t = 1/4$, then for every $v \in [0, 1]$ there is an equilibrium with $C = v$.
4. Hence no tax rate guarantees emissions below $1$. By contrast, for every $\hat v \in [0, 1]$, the global quota economy with total quota $\hat v$ (government quota vector $m = -\hat v$, government-firm share $1$) has a quota equilibrium.

**Proof.** In an equilibrium the price $p = (p_0, p_1, p_2) \in \Delta$ has $p_0 = -t$.

*Firms.* Firm 1's profit per unit is $p_2 - p_1 - t$, and firm 2's is $2t - p_2$. Linear technologies have a profit-maximizing plan only if their unit profit is at most $0$. A positive scale requires unit profit $0$, and any scale is optimal then. So profits are $0$ in equilibrium.

*Agent.* The budget is $p_1x_1 + p_2x_2 \le p_1 + tC$. If $p_2 \le 0$, electricity demand is unbounded, so $p_2 > 0$. If $p_1 < 0$, buying coal raises the budget without bound, so $p_1 \ge 0$. When $p_1 > 0$, the agent buys no coal and spends the whole budget on electricity.

*Clearing.* $x_1 = 1 - r_1$, $x_2 = r_1 - r_2 \ge 0$, and compliance requires $C = r_1 - 2r_2 \ge 0$.

*No equilibrium with $r_1 = 0$.* Then $r_2 = 0$ and $x = (0, 1, 0)$. If $p_1 > 0$, the agent would rather sell coal for electricity, so $p_1 = 0$, and then $p_2 = 1 - t$ from $\sum|p_i| = 1$. Firm 1 needs $1 - 2t \le 0$ and firm 2 needs $3t - 1 \le 0$, which is impossible.

*So $r_1 > 0$.* Then $p_2 = p_1 + t$, and $\sum|p_i| = 1$ gives $2t + 2p_1 = 1$, so $p_1 = 1/2 - t$ and $p_2 = 1/2$. Firm 2 requires $2t \le 1/2$, so $t \le 1/4$, and then $p_1 \ge 1/4 > 0$. So the agent buys no coal, and $r_1 = 1$. Firm 2's unit profit is $2t - 1/2$. If $t < 1/4$ it is negative, so $r_2 = 0$, $C = 1$ and $x = (0, 0, 1)$, and the budget holds with equality: $\tfrac12\cdot 1 = (\tfrac12 - t) + t\cdot 1$. If $t = 1/4$, any $r_2 \in [0, 1/2]$ is optimal for firm 2 and keeps $x_2 = 1 - r_2 \ge 0$ and $C = 1 - 2r_2 \in [0, 1]$. The agent's demand is then $x_2 = (p_1 + tC)/p_2 = 1 - r_2$, which clears. These cases prove parts 1–3, the existence half of part 1 coming from the constructed equilibria.

*Part 4.* By part 3 and part 2 of [the correspondence of quota and tax equilibria](quota-equilibria-and-emission-tax-equilibria-correspond.md), each equilibrium with $t = 1/4$ and $C = \hat v$ is a quota equilibrium of the global quota economy with $m = -\hat v$ and government-firm share $\lambda = 1$.

Parts 1–3 are the source's Claims 5.1–5.3 for Example 4. The existence half of part 4 is the conclusion of its Example 6, derived there from Claim 5.3 and Theorem 4. The source's proofs of the claims are in its Supplementary Material; the proof above is written on this page. The source's numerical Examples 3 and 5 (multiple tax equilibria in an exchange economy, and three quota prices for one quota) rest on computed tables and are not reproduced.

## Depends on

- [Emission tax production economies and emission tax equilibrium](emission-tax-production-economies-and-emission-tax-equilibrium.md)
- [Quota equilibria and emission tax equilibria correspond](quota-equilibria-and-emission-tax-equilibria-correspond.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; version of record: Section 5.2, Example 4 and Claims 5.1–5.3, printed pp. 380–381; Section 5.3, Example 6, printed pp. 384–385.
