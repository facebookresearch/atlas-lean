# Transfers built from the dynamic envelope formula satisfy it

Fix an allocation rule $\chi$ and a belief system $\Gamma \in \Gamma(\chi)$ (Conditions B(i)–B(ii) and Bayes' rule on positive-probability events), as in [perfect Bayesian incentive compatibility and the dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md). For each agent $i$, period $s \ge 0$, report history $\theta^{s-1}$ and current type $\theta_{is}$, put

$$D^{\chi,\Gamma}_{is}(\theta^{s-1}, \theta_{is}) = \mathbb{E}\Big[\sum_{t \ge s} I_{i,(s),t}\big(\tilde\theta^t_i, \chi^{t-1}_i(\tilde\theta)\big)\,\frac{\partial U_i(\tilde\theta, \chi(\tilde\theta))}{\partial \theta_{it}}\Big],$$

the expectation taken from agent $i$'s perspective at the truthful history $(\theta^{s-1}, \theta_{is})$ under $\chi$ and $\Gamma$, so that the dynamic envelope condition ICFOC$_{i,s}$ says that $V_{is}(\theta^{s-1}, \cdot)$ is Lipschitz with derivative $D^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ almost everywhere. Fix a type sequence $\theta'_i$ with $\|\theta'_i\| = \sum_t \delta^t |\theta'_{it}| < \infty$, let

$$Q^{\chi,\Gamma}_{is}(\theta^{s-1}, \theta_{is}) = \int_{\theta'_{is}}^{\theta_{is}} D^{\chi,\Gamma}_{is}(\theta^{s-1}, q)\,dq,$$

and, writing $U_i(\theta, x) = \sum_t \delta^t u_{it}(\theta^t, x^t)$ as in Condition U-SPR, define the transfers

$$\psi_{it}(\theta^t) = \delta^{-t} Q^{\chi,\Gamma}_{it}(\theta^{t-1}, \theta_{it}) - \delta^{-t}\,\mathbb{E}\big[Q^{\chi,\Gamma}_{i,t+1}(\tilde\theta^t, \tilde\theta_{i,t+1})\big] - \mathbb{E}\big[u_{it}(\tilde\theta^t, \chi^t(\tilde\theta^t))\big],$$

both expectations taken from agent $i$'s perspective at the truthful history $(\theta^{t-1}, \theta_{it})$. If the environment is [regular](regular-dynamic-environment.md), then the choice rule $\langle\chi,\psi\rangle$ with the belief system $\Gamma$ satisfies ICFOC, and for every agent $i$, period $s$ and truthful history $(\theta^{s-1}, \theta_{is})$ the expected discounted norm $\mathbb{E}[\|\psi_i(\tilde\theta)\|]$ from agent $i$'s perspective there is finite. Each $\psi_{it}(\theta^t)$ depends on $\theta^t$ only through agent $i$'s own types and allocations $(\theta^t_i, \chi^t_i(\theta^t))$.

## Proof sketch

The steps follow the Appendix, proof of Theorem 2(i) (pp. 642–644).

1. Bounds, (18)–(19): by U-ELC, $|\partial U_i/\partial\theta_{i\tau}| \le A_i\delta^\tau$, and by F-BIR the impulse responses satisfy $\mathbb{E}[\sum_{\tau \ge t}|I_{i,(t),\tau}|\delta^\tau]$ $\le \delta^t B_i$, so $|D^{\chi,\Gamma}_{it}| \le \delta^t A_i B_i$ and $|\delta^{-t} Q^{\chi,\Gamma}_{it}(\theta^{t-1}, \theta_{it})|$ $\le A_i B_i(|\theta_{it}| + |\theta'_{it}|)$.
2. Finiteness: the first term of $\psi_{it}$ has finite expected discounted value by (19), F-BE and $\|\theta'_i\| < \infty$; the second by (19) at $t+1$, the tower property and the same conditions; the third by U-SPR and F-BE. Hence $\mathbb{E}[\|\psi_i(\tilde\theta)\|] < \infty$, and the series $\sum_t \delta^t \psi_{it}$ converges almost surely.
3. Telescoping: by Fubini's theorem for the discounted sum and the tower property, the expected payoff at $(\theta^{s-1}, \theta_{is})$ equals a sum over periods $t < s$ that does not depend on $\theta_{is}$, plus $Q^{\chi,\Gamma}_{is}(\theta^{s-1}, \theta_{is})$, minus $\lim_{T\to\infty}\mathbb{E}[Q^{\chi,\Gamma}_{i,T+1}]$; the expectations of the other terms for $t \ge s$ cancel, and the limit is $0$ by (19), F-BE and $\|\theta'_i\| < \infty$.
4. Envelope condition: by step 1, $D^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ is bounded, and integrable on bounded intervals as the definition of $Q^{\chi,\Gamma}_{is}$ requires, so $Q^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ is Lipschitz. The Lebesgue differentiation theorem on $\mathbb{R}$ with Lebesgue measure and $K = 1$, applied to the closed balls $[q, q + 2r]$ and $[q - 2r, q]$ (each centred at distance $r$ from $q$) as $r \to 0^+$, shows that for almost every $q$ the one-sided averages $\frac{1}{h}\int_q^{q+h} D^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ and $\frac{1}{h}\int_{q-h}^q D^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ tend to $D^{\chi,\Gamma}_{is}(\theta^{s-1}, q)$ as $h \to 0^+$. These are the difference quotients of $Q^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ at $q$, so its derivative is $D^{\chi,\Gamma}_{is}(\theta^{s-1}, \cdot)$ almost everywhere. This is ICFOC$_{i,s}$.

The own-information measurability of each $\psi_{it}$ holds because both expectations in its definition are taken given agent $i$'s information at that history, which consists of his types and his allocations.

## Depends on

- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)
- [Regular dynamic environment](regular-dynamic-environment.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.2, formulas (6)–(7), Theorem 2(i) and Remark 3 (pp. 618–619); proof in the Appendix, proof of Theorem 2, part (i) (pp. 642–644).
