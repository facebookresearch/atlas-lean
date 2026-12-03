# Quota equilibria and emission tax equilibria correspond

Use [quota production economies](quota-production-economies-and-quota-equilibrium.md) and [emission tax production economies](emission-tax-production-economies-and-emission-tax-equilibrium.md) with the same agents, consumption sets, preference maps, endowments and private firms $J'$. Identify a production profile of the private firms with the profile in which the government firm $0$ produces $0$. The government firm's production set is $Y_0 = \{0\}$, so this changes neither aggregate production nor any preference.

**Theorem.**

1. *(Quota to tax.)* Let $(\bar x, \bar y, \bar p)$ be a quota equilibrium of a quota production economy $E$ with total quota vector $m = \sum_j m(j)$. Suppose, as a hypothesis added on this page, that $\mathrm{proj}_k(\bar p)\cdot m \neq 0$ and

    $$
    \mathrm{proj}_k(\bar p)\cdot m(j)/\mathrm{proj}_k(\bar p)\cdot m \ge 0
    $$

    for every firm $j$. Let $F$ be the emission tax production economy with private firms $J'$, compliance region $V_n = \mathbb{R}_{\le 0}$ for $n \le k$ and $V_n = Z(m)_n$ for $n > k$, tax rate $t = -\mathrm{proj}_k(\bar p)$, and rebate scheme

    $$
    \lambda(\omega) = \frac{\sum_{j} \theta_{\omega j}\,\mathrm{proj}_k(\bar p)\cdot m(j)}{\mathrm{proj}_k(\bar p)\cdot m}.
    $$

    Then $(\bar x, \bar y, \bar p)$ is a $V$-compliant emission tax equilibrium of $F$. If $k = 1$ and $m \neq 0$, the sign condition holds automatically, and $\lambda(\omega) = \sum_j \theta_{\omega j}m(j)/m$ does not depend on $\bar p$.

2. *(Tax to quota.)* Let $(\bar x, \bar y, \bar p)$ be a $V$-compliant emission tax equilibrium of an emission tax production economy $F$. Let $E$ be the global quota economy with firms $J' \cup \{0\}$, government quota vector $m = m(0) = -C(\bar x, \bar y)$ (private quotas $0$), compliance region $Z(m) = \{m\} \times \prod_{n > k}V_n$, private shares as in $F$, and government-firm shares $\theta_{\omega 0} = \lambda(\omega)$. Then $m \le 0$, and $(\bar x, \bar y, \bar p)$ is a quota equilibrium of $E$.

3. *(Realization as a global quota equilibrium.)* Under the hypotheses of part 1, let $E'$ be the global quota economy obtained from $E$ by setting every private quota to $0$, the government quota to $m'(0) = m$, and the government-firm shares to $\theta'_{\omega 0} = \lambda(\omega)$, with private shares unchanged. Then $(\bar x, \bar y, \bar p)$ is a quota equilibrium of $E'$. When $k = 1$ and $m \neq 0$, these shares, $\sum_j\theta_{\omega j}m(j)/m$, do not depend on the equilibrium, so every quota equilibrium of $E$ with $\bar p_1 \neq 0$ is a quota equilibrium of the single global quota economy $E'$.

**Proof.** In both directions, aggregate production, the profit-maximizing sets $S_j(\bar p)$ of the private firms and all preferences are the same in $E$ and $F$. The government firm, with $Y_0 = \{0\}$, maximizes profit trivially. It remains to compare compliance and budgets at $(\bar x, \bar y, \bar p)$. Write

$$
\Sigma = \sum_\omega\bar x(\omega) - \sum_\omega e(\omega) - \sum_j\bar y(j),
$$

so that $C(\bar x, \bar y) = -\mathrm{proj}_k(\Sigma)$.

*Part 1.* The weights $\lambda(\omega)$ are nonnegative by the sign condition. They sum to $1$, because $\sum_\omega\theta_{\omega j} = 1$ for each $j$. Also $t = -\mathrm{proj}_k(\bar p) \in \mathrm{proj}_k(\Delta)$, because $\Delta$ is symmetric, so $F$ is an emission tax production economy and condition 1 holds. Compliance in $E$ gives $\mathrm{proj}_k(\Sigma) = m \le 0$ and $\Sigma_n \in Z(m)_n = V_n$ for $n > k$, so $\Sigma \in V$. For the budgets, $C(\bar x, \bar y) = -m$, so $t\cdot C(\bar x, \bar y) = \mathrm{proj}_k(\bar p)\cdot m$, and

$$
\lambda(\omega)\, t\cdot C(\bar x, \bar y) = \sum_j\theta_{\omega j}\,\mathrm{proj}_k(\bar p)\cdot m(j).
$$

Since $\bar y(0) = 0$, the right-hand side of agent $\omega$'s quota budget at $(\bar y, \bar p)$ equals that of the emission tax budget at $(\bar x, \bar y, \bar p)$. So $B_\omega(\bar y, \bar p) = B^t_\omega(\bar x, \bar y, \bar p)$, the demand sets coincide, and $\bar x(\omega) \in D^t_\omega(\bar x, \bar y, \bar p)$. For $k = 1$ with $m \neq 0$, every $m(j) \le 0$ and $m < 0$, so each $\mathrm{proj}_1(\bar p)m(j)/(\mathrm{proj}_1(\bar p)m) = m(j)/m \ge 0$ whenever $\bar p_1 \neq 0$, which $\mathrm{proj}_1(\bar p)\cdot m \neq 0$ guarantees.

*Part 2.* Condition 4 gives $\mathrm{proj}_k(\Sigma) \le 0$, so $m = -C(\bar x, \bar y) = \mathrm{proj}_k(\Sigma) \le 0$. Hence $m(0) \in \mathbb{R}^k_{\le 0}$ is an admissible quota, and $\Sigma \in Z(m)$. The government-firm shares $\lambda(\omega) \ge 0$ sum to $1$. Agent $\omega$'s quota budget has right-hand side

$$
\bar p\cdot e(\omega) + \sum_{j \in J'}\theta_{\omega j}\,\bar p\cdot\bar y(j) + \lambda(\omega)\,\mathrm{proj}_k(\bar p)\cdot m,
$$

and

$$
\mathrm{proj}_k(\bar p)\cdot m = (-t)\cdot(-C(\bar x, \bar y)) = t\cdot C(\bar x, \bar y)
$$

by condition 1. So the budget and demand sets coincide with those of $F$.

*Part 3.* $E'$ has the same compliance region $Z(m)$, the same aggregate production and the same profit-maximizing sets. Agent $\omega$'s quota budget in $E'$ has right-hand side

$$
\bar p\cdot e(\omega) + \sum_{j \in J'}\theta_{\omega j}\,\bar p\cdot\bar y(j) + \lambda(\omega)\,\mathrm{proj}_k(\bar p)\cdot m.
$$

By the display in the proof of part 1, the last term equals $\sum_j\theta_{\omega j}\,\mathrm{proj}_k(\bar p)\cdot m(j)$, so the budget equals that in $E$ at $(\bar y, \bar p)$.

Parts 1 and 2 are the source's Theorems 3 and 4, and part 3 its Propositions 1 and 2, here proved on the page. The source proves Theorem 3 in its Appendix A.5 by reducing it to Propositions 1 and 2, whose proofs are in its Supplementary Material. The proofs above are direct budget comparisons. One note on part 1:

- The sign condition is added on this page. It makes the displayed $\lambda$ nonnegative, as a rebate scheme requires, and it holds automatically when $k = 1$ and $m \neq 0$.

The correspondence depends on the equilibrium: the rebate scheme in part 1 depends on $\bar p$ when $k > 1$. So different quota equilibria may correspond to different tax economies, and the source's examples show that a single tax rate can support equilibria with different emissions.

## Depends on

- [Quota production economies and quota equilibrium](quota-production-economies-and-quota-equilibrium.md)
- [Emission tax production economies and emission tax equilibrium](emission-tax-production-economies-and-emission-tax-equilibrium.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; version of record: Section 3.1, Propositions 1 and 2, printed pp. 371–372; Section 5.1, Theorems 3 and 4, printed pp. 376–377; Appendix A.5, printed pp. 389–390.
