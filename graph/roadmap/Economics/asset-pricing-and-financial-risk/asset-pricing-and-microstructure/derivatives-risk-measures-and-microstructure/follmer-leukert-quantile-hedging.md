# Follmer-Leukert quantile hedging

With initial capital below the superhedging price, the probability of hedging a claim successfully is maximized by superhedging a knock-out version of the claim on a Neyman-Pearson set defined by the ratio of the physical density to the claim-weighted pricing density, provided that this set, if necessary enlarged by a part of the ties, uses up the capital exactly.

**Setting.** Let the discounted price $X$ be a semimartingale on $[0,T]$ with a unique equivalent martingale measure $\mathbb{P}^\ast$. Let $H\ge0$ be $\mathcal{F}_T$-measurable with $H_0=\mathbb{E}^\ast[H]\in(0,\infty)$ and fix capital $\tilde v\in(0,H_0)$. Admissible strategies $\xi$ have value $V_t=V_0+\int_0^t\xi\,\mathrm{d}X\ge0$. The success set of $\xi$ is $\{V_T\ge H\}$.

**Theorem (Föllmer and Leukert 1999).** Let

$$
\tilde c=\inf\Big\{c\ge0:\ \mathbb{E}^\ast\big[H\,\mathbf{1}_{\{\mathrm{d}\mathbb{P}/\mathrm{d}\mathbb{P}^\ast>cH\}}\big]\le\tilde v\Big\},\qquad \tilde A=\Big\{\frac{\mathrm{d}\mathbb{P}}{\mathrm{d}\mathbb{P}^\ast}>\tilde cH\Big\}.
$$

If $\mathbb{E}^\ast[H\mathbf{1}_{\tilde A}]=\tilde v$, then the replicating strategy of the knock-out claim $H\mathbf{1}_{\tilde A}$ maximizes $\mathbb{P}(V_T\ge H)$ over all admissible strategies with $V_0\le\tilde v$, and the maximal success probability is $\mathbb{P}(\tilde A)$. If the likelihood-ratio equality set has a measurable subset $B$ with $\mathbb{E}^\ast[H\mathbf{1}_B]=\tilde v-\mathbb{E}^\ast[H\mathbf{1}_{\tilde A}]$, replicate $H\mathbf{1}_{\tilde A\cup B}$. Otherwise the fractional Neyman–Pearson test solves a relaxed problem and need not give an attainable success probability in the original market. The incomplete-market superhedging formulation requires a separate composite testing statement.

## Expansion

- Show any admissible strategy with success set $A$ superhedges $H\mathbf{1}_A$, so $\mathbb{E}^\ast[H\mathbf{1}_A]\le\tilde v$.
- Reduce to maximizing $\mathbb{P}(A)$ subject to $\mathbb{Q}^\ast(A)\le\tilde v/H_0$, where $\mathrm{d}\mathbb{Q}^\ast/\mathrm{d}\mathbb{P}^\ast=H/H_0$.
- Solve the relaxed problem, with tests instead of sets, by the Neyman-Pearson lemma, which gives a threshold rule. If an indicator can spend the budget exactly in this way, take the level set $\tilde A$ and, if necessary, a suitable measurable part $B$ of the ties. Otherwise the relaxed test spends the budget by randomizing on the ties, without giving an attainable set. For example, on a one-point space with a constant price, $H=1$ and $\tilde v=\frac12$, everything is a tie and the test is the constant $\frac12$.
- Replicate, or in the incomplete case superhedge via optional decomposition, the knock-out claim.

## Depends on

- [Equivalent martingale measure](../arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md)
- [Admissible self-financing strategy](../arbitrage-ftap-and-martingale-duality/admissible-self-financing-strategy.md)

## Proof depends on

- [El Karoui-Quenez superreplication](../arbitrage-ftap-and-martingale-duality/el-karoui-quenez-superreplication.md)

## Sources

- [H. Föllmer and P. Leukert, Quantile hedging, Finance and Stochastics 3 (1999), 251-273](https://doi.org/10.1007/s007800050062)
