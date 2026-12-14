# Binomial leverage theorem

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. The max min contract is $j^* = d_D$; suppose that $j^* \in J$.

Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium with $p > 0$ and $\pi_{j^*} > 0$. Let $\bigl((p, \pi), (c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$ be the equilibrium of the [binomial no-default theorem](binomial-no-default-theorem.md), in which only $j^*$ is traded. Leverage is measured by the average [loan to value](loan-to-value-and-leverage-of-debt-contracts.md) $\mathrm{LTV}_Y$ of the trades $\bar\varphi^h$.

**Theorem.** If some investor sells $j^*$ in this equilibrium, that is, $\bar\varphi^h_{j^*} > 0$ for some $h$, then

$$\mathrm{LTV}_Y = \frac{\pi_{j^*}}{p} = \frac{d_D / (1 + r_{j^*})}{p} = \frac{d_D / p}{1 + r_{j^*}}.$$

That is, equilibrium leverage is the worst-case gross return $d_D / p$ of the asset divided by the riskless gross interest rate $1 + r_{j^*}$.

**Proof.** Only $j^*$ is traded, so with $\sigma = \sum_h \max\{0, \bar\varphi^h_{j^*}\} > 0$,

$$\mathrm{LTV}_Y = \frac{\sigma\, \pi_{j^*}}{\sigma\, p} = \frac{\pi_{j^*}}{p}.$$

Since $1 + r_{j^*} = j^* / \pi_{j^*} = d_D / \pi_{j^*}$, we have $\pi_{j^*} = d_D / (1 + r_{j^*})$. Because $j^* = d_D \le d_s$ in both states, the contract $j^*$ never defaults, so $1 + r_{j^*}$ is the riskless gross rate. ∎

The hypotheses $p > 0$ and $\pi_{j^*} > 0$ hold under the conditions of [binomial state pricing](binomial-state-pricing.md), which give $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b) j^*$ with $a, b > 0$. $\mathrm{LTV}_Y$ is undefined when no contract is sold, so the theorem is stated for equilibria in which $j^*$ is sold.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)
- [Loan to value and leverage of debt contracts](loan-to-value-and-leverage-of-debt-contracts.md)
- [Binomial no-default theorem](binomial-no-default-theorem.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.4.1, the Binomial Leverage Theorem and its proof, p. 2212, with equations (2) and (4), pp. 2199–2200.
