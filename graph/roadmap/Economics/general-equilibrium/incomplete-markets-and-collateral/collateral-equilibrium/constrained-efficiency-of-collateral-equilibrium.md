# Constrained efficiency of collateral equilibrium

Consider an [economy with collateralized securities](economy-with-collateralized-securities.md) and a collateral equilibrium with prices $p \in \mathbb{R}^{L(1+S)}_{++}$, $q \in \mathbb{R}^J_+$ and plans $(x^i, \varphi^i, \psi^i)$. Call a family of plans $(\hat x^i, \hat\varphi^i, \hat\psi^i)$, with $\hat x^i \in \mathbb{R}^{L(1+S)}_+$ and $\hat\varphi^i, \hat\psi^i \in \mathbb{R}^J_+$, *admissible* if:

1. it is socially feasible: $\sum_i \hat x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$ and $\sum_i \hat\varphi^i = \sum_i \hat\psi^i$;
2. each plan satisfies the collateral constraint $\hat x^i_0 \ge \operatorname{Coll}(\hat\psi^i)$;
3. each plan satisfies the budget constraint of every state $s \ge 1$ at the equilibrium prices $p$, with deliveries equal to the minimum of the promise and the value of the collateral:

    $$p_s \cdot \hat x^i_s + \operatorname{Del}(\hat\psi^i, s, p) \le p_s \cdot e^i_s + p_s \cdot F_s(\hat x^i_0) + \operatorname{Del}(\hat\varphi^i, s, p).$$

**Theorem.** No admissible family of plans Pareto dominates the equilibrium plans. That is, there is no admissible family with $u_i(\hat x^i) \ge u_i(x^i)$ for every $i$ and $u_i(\hat x^i) > u_i(x^i)$ for some $i$.

**Proof.** Write

$$b_0(\hat x, \hat\varphi, \hat\psi) = p_0 \cdot e^i_0 + q \cdot \hat\psi - p_0 \cdot \hat x_0 - q \cdot \hat\varphi$$

for consumer $i$'s date-$0$ budget slack. A plan satisfying conditions 2 and 3 with $b_0 \ge 0$ lies in consumer $i$'s budget set.

*Step 1: an admissible plan with positive date-0 slack can be strictly improved within the budget set.* Let $(\hat x, \hat\varphi, \hat\psi)$ satisfy conditions 2 and 3 for consumer $i$, with $b_0 > 0$. Fix a commodity $\ell$, and add $\epsilon\, \delta_{0\ell}$ to date-$0$ consumption, with $0 < \epsilon\, p_{0\ell} \le b_0$. The collateral constraint and the date-$0$ budget still hold.

- If commodity $0\ell$ is perishable, the new plan satisfies every constraint, and by Assumption 3(d) its utility is strictly higher.
- Otherwise $F(s, \delta_{0\ell}) \ne 0$ for some state $s$. Since $F_s$ is linear and positive and $p_s \gg 0$, the state-$s$ income rises by $\epsilon\, p_s \cdot F_s(\delta_{0\ell}) > 0$. Spend it on more of some commodity $s m$. All constraints still hold, consumption weakly rises everywhere and strictly in spot $s \ge 1$, so by Assumption 3(c) utility is strictly higher.

*Step 2: the date-0 budgets.* Suppose an admissible family Pareto dominates the equilibrium plans.

- If $u_i(\hat x^i) > u_i(x^i)$, then $b_0 < 0$ for $i$'s plan. Otherwise that plan would lie in $i$'s budget set and beat the optimal $x^i$.
- If $u_i(\hat x^i) \ge u_i(x^i)$, then $b_0 \le 0$. Otherwise Step 1 would give a plan in $i$'s budget set with utility above $u_i(\hat x^i) \ge u_i(x^i)$.

*Step 3: summing.* Summing over consumers, with at least one strict inequality,

$$p_0 \cdot \sum_i \hat x^i_0 + q \cdot \sum_i \hat\varphi^i > p_0 \cdot \sum_i e^i_0 + q \cdot \sum_i \hat\psi^i.$$

Social feasibility gives $\sum_i \hat x^i_0 = \sum_i e^i_0$ in the date-$0$ components and $\sum_i \hat\varphi^i = \sum_i \hat\psi^i$, so the two sides are equal, a contradiction. ∎

The alternative plans face the equilibrium prices in every state at date 1. So the theorem compares security structures and trades that leave date-1 prices unchanged: among those, the market's choice cannot be Pareto improved.

The page assumes condition 2. The source lists only social feasibility, that the plans 'given date 0 decisions, respect each consumer's budget set at every state s at date 1 at the given equilibrium prices', and deliveries equal to 'the minimum of the promise and the value of collateral'; its proof uses condition 2.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

None.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 7, Theorem 4 (constrained efficiency) and its proof, and the discussion after it, p. 485, with the budget sets of Section 2.6 and Assumption 3, pp. 450–451.
