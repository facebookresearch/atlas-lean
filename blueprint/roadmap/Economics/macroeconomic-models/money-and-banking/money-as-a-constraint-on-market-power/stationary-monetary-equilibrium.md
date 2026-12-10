# Stationary monetary equilibrium

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md) with $\beta < \mu$, let $\iota = (\mu - \beta)/\beta$ be the nominal policy rate. In a
[monetary equilibrium](equilibrium-of-the-payments-economy.md) let $\varphi^m_t = p_{1t}/p_{2t}$, let $Z_{it} = M_t/p_{it}$ for $i \in \{1, 2\}$ be real balances, let $\rho_t = p_{2t}/q_t - 1$ be the
interest rate on the inside bond, and let $\mathcal V_t = p_{1t}\bar Y_{Ct}/M_t$ be the velocity of money. With $\varphi^n$ as in [equilibrium without money](equilibrium-without-money.md), let

$$\bar\iota = \frac{1}{\alpha\theta}\cdot\frac{\kappa - \underline\kappa}{\underline\kappa} .$$

**Proposition 3.** Assume $\varphi^n < u'(0)$, $0 < \alpha\theta < 1$ and $\underline\kappa > 0$, and consider stationary monetary equilibria in which good 1 is produced.

1. If $0 < \iota < \bar\iota$, there is a unique such equilibrium, in the sense of its prices, real balances, interest rate, velocity and allocation of good 1. In it

    $$\rho = \iota,\qquad \varphi^m = \frac{\kappa}{1 + \alpha\theta\iota},\qquad Z_1 = \frac{Z_2}{\varphi^m} = (1 - \alpha)y^m,\qquad \mathcal V = \frac{1}{1 - \alpha},$$

    where $y^m = D((1 + \iota)\varphi^m)$ is the consumption and production of good 1, and $p_{it} = M_t/Z_i$ and $q_t = p_{2t}/(1 + \rho)$.

2. As $\iota \to 0$, $\varphi^m \to \kappa$ and $y^m \to y^\star$.
3. As $\iota \to \bar\iota$, $\varphi^m \to \underline\kappa$ and $y^m \to \bar y^n_C$, the consumption of good 1 without money.

*Proof.* We use the source's Lemma 5, proved in its supplementary material. It reduces a stationary monetary equilibrium to real variables with
$Z_1, Z_2 > 0$ satisfying the market-clearing conditions (74)–(76) and the optimality conditions (77)–(83), with $\varphi^m = Z_2/Z_1$, $\varphi = (1 + \rho)\varphi^m$ and the producer's
expected revenue

$$R^m(\varphi^m, \varphi) = \underline\kappa + \alpha\theta(\varphi - \underline\kappa)\mathbb I_{\{\underline\kappa<\varphi\}} + (1 - \alpha\theta)(\varphi^m - \underline\kappa)\mathbb I_{\{\underline\kappa<\varphi^m\}} .$$

- *Restrictions.* As in the source's proof: $\rho \ge 0$, so $\varphi^m \le \varphi$; production requires $\kappa = R^m(\varphi^m, \varphi)$ and $\underline\kappa < \varphi$; and the Euler equations (77), with
    $1 + \alpha\theta\rho < 1 + \rho$ when $\rho > 0$, give $\omega_P = 0$ and $\omega_B + \omega_C = 1$, with $1 + \rho = \mu/\beta$, so $\rho = \iota > 0$.

- *The configuration.* If $\varphi^m < \underline\kappa$, conditions (74)–(83) force $Z_1 = 0$, as the source notes, so the economy is not monetary. Hence
    $\underline\kappa \le \varphi^m < \varphi$, and $\kappa = R^m$ reads

    $$\kappa = \alpha\theta\varphi + (1 - \alpha\theta)\varphi^m = \varphi^m(1 + \alpha\theta\iota) .$$

- *The other variables.* Consumers buy $D(\varphi) = y^m$, which is also production; all producers sell, so $\bar Y_P = \alpha y^m$ and $\tilde Y_P = (1 - \alpha)y^m$; no money is held idle, $\bar\omega_i = 0$; and (76)
    gives $Z_1 = (1 - \alpha)y^m$. Velocity is $\bar Y_C/Z_1 = 1/(1 - \alpha)$, and the nominal prices follow from the definitions.

- *Existence.* It remains to check $\underline\kappa \le \varphi^m$, which is $\iota \le \bar\iota$, and that $D(\varphi)$ is defined. The price $\varphi = (1 + \iota)\kappa/(1 + \alpha\theta\iota)$ is
    increasing in $\iota$, equals $\kappa$ at $\iota = 0$ and $\varphi^n$ at $\iota = \bar\iota$, so $\varphi \le \varphi^n < u'(0)$.

- *Limits.* As $\iota \to 0$, $\varphi^m \to \kappa$ and $\varphi \to \kappa$, so $y^m \to D(\kappa) = y^\star$. As $\iota \to \bar\iota$, $1 + \alpha\theta\bar\iota = \kappa/\underline\kappa$, so $\varphi^m \to \underline\kappa$ and $\varphi \to \underline\kappa(1 + \bar\iota) = \varphi^n$, so
    $y^m \to D(\varphi^n) = \bar y^n_C$. $\square$

The source states Proposition 3 for $0 \le \iota < \bar\iota$, with uniqueness; its proof assumes $\alpha\theta < 1$ and, at $\iota = 0$, finds a set of equilibria with $\varphi^m = \kappa$ and a
range of real balances. This page states the case $0 < \iota < \bar\iota$, where the proof gives uniqueness of the variables listed, and the limits; the case $\iota = 0$
and the source's statement on the range of real balances at that limit are not stated here. The restriction $\underline\kappa > 0$ makes $\bar\iota$ finite.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)
- [Equilibrium of the payments economy](equilibrium-of-the-payments-economy.md)
- [Equilibrium without money](equilibrium-without-money.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 5, equations (14)–(20) and Proposition 3 (pp.1187–1188), and the supplementary material, Appendix C, Lemma 5 and the proof of Proposition 3 (supplement pp.7–12).
