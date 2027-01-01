# Birge-Massart minimal penalties and the slope heuristics

In Gaussian regression over a nested chain of linear models, any nonnegative penalty below $(1-\eta)\sigma^2D/n$ selects a model of dimension at least $\eta D_{\max}/2$ with overwhelming probability, while penalties $K\sigma^2D/n$ with $K > 1$ give an oracle inequality.

Let $Y = s + \sigma\xi$ in $\mathbb{R}^n$ with $s \in \mathbb{R}^n$ arbitrary, $\xi \sim N(0, I_n)$, $\sigma > 0$ and $\|v\|^2 = \frac1n\sum_iv_i^2$. Let $(S_D)_{D \in \mathcal{D}}$ be a nested chain of linear subspaces indexed by their distinct dimensions $\mathcal{D} \subseteq \{0, 1, \dots, D_{\max}\}$ with $D_{\max} \in \mathcal{D}$; let $\hat s_D = \Pi_DY$ and $s_D = \Pi_Ds$ be orthogonal projections, and let $\hat D$ minimize $\|Y - \hat s_D\|^2 + \operatorname{pen}(D)$ (any fixed tie rule).

**Theorem (minimal penalty; nested-chain specialization of Birge-Massart).** The constants in (i) come from the derivation in the expansion for this nested-chain setting, not from the statement of the 2007 paper. (i) If $0 \le \operatorname{pen}(D) \le (1 - \eta)\sigma^2D/n$ for all $D$, with $\eta \in (0,1)$, then

$$
\Pr\Big( \hat D \le \frac{\eta D_{\max}}{2} \Big) \le 3(D_{\max} + 1)\,e^{-\eta^2D_{\max}/64},
$$

and with probability at least $1 - 3(D_{\max}+1)e^{-\eta^2D_{\max}/64} - e^{-\eta D_{\max}/32}$ the risk satisfies $\|s - \hat s_{\hat D}\|^2 \ge \sigma^2\eta D_{\max}/(4n)$. (ii) If $\operatorname{pen}(D) = K\sigma^2D/n$ with $K > 1$, then

$$
\mathbb{E}\|s - \hat s_{\hat D}\|^{2} \le C(K)\Big( \min_{D \in \mathcal{D}}\Big( \|s - s_D\|^{2} + \frac{\sigma^2D}{n} \Big) + \frac{\sigma^2}{n} \Big),
$$

with $C(K)$ depending only on $K$, as a consequence of the Gaussian model selection oracle inequality of Birge and Massart (2001, Theorem 2). The jump of $\hat D$ near the penalty level $\sigma^2D/n$ is what the slope heuristics exploit: estimate the minimal penalty from data and use twice it.

## Expansion

Since $\|Y - \hat s_D\|^2 = \|Y\|^2 - \|\Pi_DY\|^2$, minimizing the criterion amounts to minimizing $-\|\Pi_DY\|^2 + \operatorname{pen}(D)$; the model-independent term $\|Y\|^2$ is subtracted. For (i), if $D_{\max} = 0$ the probability bounds are trivial. Let $D_{\max} \ge 1$, and compare each $D \le \eta D_{\max}/2$ only with $D_{\max}$: the largest model beats this particular competitor whenever $\|(\Pi_{D_{\max}} - \Pi_D)Y\|^2 > (1-\eta)\sigma^2D_{\max}/n$. Writing $a = (\Pi_{D_{\max}} - \Pi_D)s$ and $\xi' = (\Pi_{D_{\max}} - \Pi_D)\xi$, one has $\|a + \sigma\xi'\|^2 \ge \sigma^2(\|\xi'\|^2 - g^2/n)$ with $g \sim N(0,1)$, and $n\|\xi'\|^2 \sim \chi^2_{D'}$ with $D' \ge (1 - \eta/2)D_{\max}$; the Laurent-Massart chi-square lower tail $\Pr(\chi^2_{D'} \le D' - 2\sqrt{D'x}) \le e^{-x}$ and the Gaussian tail $\Pr(g^2 > t) \le 2e^{-t/2}$, with a union bound over at most $D_{\max} + 1$ models, give the bound. The risk statement uses $\|s - \hat s_D\|^2 = \|s - s_D\|^2 + \sigma^2\|\Pi_D\xi\|^2$ and monotonicity of $\|\Pi_D\xi\|$ along the chain. For (ii), pick $\epsilon > 0$ with $(1 + \sqrt{2\epsilon})^2 < K$ and apply the Gaussian model selection theorem with weights $L_D = \epsilon$, whose sum $\sum_De^{-\epsilon D}$ is at most $1/(1 - e^{-\epsilon})$, a bound that depends only on $K$. A good expansion adds pages for chi-square tail bounds and the criterion comparison.

## Depends on

- [Barron-Birge-Massart risk bounds for model selection via penalization](penalized-model-selection-risk-bounds.md)

## Proof depends on

- [Barron-Birge-Massart risk bounds for model selection via penalization](penalized-model-selection-risk-bounds.md)
- [Tail bound for the χ²ₙ distribution](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/measure-real-abs-chi-sq-mean-sub-one-ge.md)
- [Concentration of Lipschitz functions of Gaussian variables](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md)

## Sources

- Lucien Birge, Pascal Massart, *Minimal penalties for Gaussian model selection*, Probability Theory and Related Fields 138(1-2) (2007), Theorems 1 and 2 (minimal penalties and the dimension jump). <https://doi.org/10.1007/s00440-006-0011-8>
