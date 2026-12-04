# Welfare with and without money

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), assume $v(x) = x$, $\varphi^n < u'(0)$, $0 < \alpha < 1$, $0 < \theta < 1$ and $\underline\kappa > 0$, and
measure welfare by the equally weighted sum of all agents' expected discounted utilities at the beginning of a period. Let $\mathcal W^\star$, $\mathcal W^n$ and $\mathcal W^m$ be
welfare under the planner's solution, in the [equilibrium without money](equilibrium-without-money.md) and in the [stationary monetary equilibrium](stationary-monetary-equilibrium.md).
By the source's Lemma 6, proved in its supplementary material, and its equation (27),

$$(1 - \beta)\mathcal W^\star = w(\kappa),\qquad (1 - \beta)\mathcal W^m = w(\varphi),\qquad (1 - \beta)\mathcal W^n = w(\varphi^n) - \frac{1 - \alpha}{\alpha\theta}(\kappa - \underline\kappa)D(\varphi^n),$$

where $w(\phi) = u(D(\phi)) - \kappa D(\phi)$ and $\varphi = (1 + \iota)\varphi^m$ is the effective price of good 1.

**Proposition 4.**

1. For $\iota \in (0, \bar\iota)$, $\mathcal W^m$ is strictly decreasing in $\iota$, and $\mathcal W^n < \mathcal W^m < \mathcal W^\star$.
2. In the cashless limit $\alpha \to 1$, with $\varphi^{n*} < u'(0)$ and $\iota \in (0, \bar\iota^*]$, the limit of $\mathcal W^m$ is strictly decreasing in $\iota$, and

    $$\lim_{\alpha\to1}\mathcal W^n \le \lim_{\alpha\to1}\mathcal W^m < \mathcal W^\star,$$

    with the first inequality strict unless $\iota = \bar\iota^*$.

*Proof.*

- *The function $w$.* Since $D$ is differentiable and decreasing with $u'(D(\phi)) = \phi$, $w'(\phi) = (\phi - \kappa)D'(\phi)$, so $w$ is strictly decreasing on $[\kappa, u'(0))$, with
    its maximum at $\kappa$.

- *Part 1.* By the stationary equilibrium, $\varphi = (1 + \iota)\kappa/(1 + \alpha\theta\iota)$, which is strictly increasing in $\iota$, with $\kappa < \varphi < \varphi^n$ for $\iota \in (0, \bar\iota)$. So $\mathcal W^m = w(\varphi)/(1 - \beta)$
    is strictly decreasing, and $w(\kappa) > w(\varphi) > w(\varphi^n)$. Since $D(\varphi^n) > 0$, $w(\varphi^n)$ exceeds $(1 - \beta)\mathcal W^n$.

- *Part 2.* By the [cashless limit](cashless-limit-of-the-payments-economy.md) and continuity of $u$ and $D$, the limits of $(1 - \beta)\mathcal W^n$ and $(1 - \beta)\mathcal W^m$ are $w(\varphi^{n*})$ and
    $w(\varphi^*)$, where $\varphi^* = (1 + \iota)\kappa/(1 + \theta\iota)$. This price is strictly increasing in $\iota$ and exceeds $\kappa$ for $\iota > 0$, so the limit of $\mathcal W^m$ is strictly decreasing
    and below $\mathcal W^\star$. Finally,

    $$\varphi^{n*} - \varphi^* = \frac{1 - \theta}{\theta}\cdot\frac{(\kappa - \underline\kappa)(1 + \theta\iota) - \theta\kappa\iota}{1 + \theta\iota} = \frac{1 - \theta}{\theta}\cdot\frac{\theta\underline\kappa(\bar\iota^* - \iota)}{1 + \theta\iota},$$

    which is nonnegative, and zero only at $\iota = \bar\iota^*$. $\square$

The source states Proposition 4 for $\iota \in [0, \bar\iota]$ and, in the cashless limit, for $\iota \in [0, \bar\iota^*]$, including equality with $\mathcal W^\star$ at $\iota = 0$; the case $\iota = 0$ is not stated here, in
line with the linked pages. Its Proposition 5, on the compensating variation for small $\iota$, is stated as an approximation and is not stated here.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)
- [Equilibrium without money](equilibrium-without-money.md)
- [Stationary monetary equilibrium](stationary-monetary-equilibrium.md)

## Proof depends on

- [Cashless limit of the payments economy](cashless-limit-of-the-payments-economy.md)

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 6.2, equations (27)–(29) and Proposition 4 (pp.1193–1194), and the supplementary material, Appendix D, Lemma 6 and the proof of Proposition 4 (supplement pp.23–26).
