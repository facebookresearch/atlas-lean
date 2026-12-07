# Cashless limit of the payments economy

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), with $\theta > 0$, let all other parameters be fixed and let $\alpha \to 1$, the limit
in which almost every producer has access to a banker. Part 2 also assumes $\theta < 1$ and $\underline\kappa > 0$, as on the stationary-equilibrium page. Let

$$\varphi^{n*} = \kappa + \frac{1 - \theta}{\theta}(\kappa - \underline\kappa),\qquad \bar\iota^* = \frac1\theta\cdot\frac{\kappa - \underline\kappa}{\underline\kappa},$$

and assume $\varphi^{n*} < u'(0)$.

1. *Corollary 1.* In the [equilibrium without money](equilibrium-without-money.md), $\varphi^n \to \varphi^{n*}$, and consumption and production of good 1 both converge to $D(\varphi^{n*})$.
2. *Corollary 2.* For $\iota \in (0, \bar\iota^*]$, in the [stationary monetary equilibrium](stationary-monetary-equilibrium.md), $Z_i$, $1/p_{it}$ and $1/\mathcal V$ converge to $0$ for $i \in \{1, 2\}$,

    $$\varphi^m \to \frac{\kappa}{1 + \theta\iota},\qquad y^m \to D\Bigl(\frac{1 + \iota}{1 + \theta\iota}\kappa\Bigr) .$$

*Proof.*

- *Applicability.* The thresholds of the linked pages depend on $\alpha$ as

    $$\varphi^n = \kappa + \frac{1 - \alpha\theta}{\alpha\theta}(\kappa - \underline\kappa),\qquad \bar\iota = \frac{1}{\alpha\theta}\cdot\frac{\kappa - \underline\kappa}{\underline\kappa} .$$

    As $\alpha \to 1$, $\varphi^n$ decreases to $\varphi^{n*}$, so $\varphi^n < u'(0)$ for $\alpha$ close to $1$; under the assumptions of part 2, also $0 < \alpha\theta < 1$. For $\alpha < 1$, $\bar\iota > \bar\iota^*$, so every $\iota \in (0, \bar\iota^*]$ lies in
    $(0, \bar\iota)$, and both linked results apply.

- *Corollary 1.* Consumption is $D(\varphi^n)$ and production is $D(\varphi^n)/\alpha$. Since $u'$ is continuous and strictly decreasing, $D$ is continuous, so both converge to $D(\varphi^{n*})$.
- *Corollary 2.* By the stationary equilibrium, $\varphi^m = \kappa/(1 + \alpha\theta\iota)$ and $y^m = D((1 + \iota)\varphi^m)$, which converge to the stated limits by continuity of $D$. Then
    $Z_1 = (1 - \alpha)y^m \to 0$, $Z_2 = \varphi^mZ_1 \to 0$, $1/p_{it} = Z_i/M_t \to 0$ and $1/\mathcal V = 1 - \alpha \to 0$. $\square$

The source states these as corollaries of its Propositions 2 and 3 without separate proofs; the proofs are this page's own. It states
Corollary 2 for $\iota \in [0, \bar\iota^*]$; the case $\iota = 0$, where the stationary monetary equilibrium is not unique, is not stated here. The source's discussion of
the comparison between the two limits is not stated here.

## Depends on

- [Equilibrium without money](equilibrium-without-money.md)
- [Stationary monetary equilibrium](stationary-monetary-equilibrium.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 6, Corollaries 1 and 2 and equations (21)–(25) (p.1190).
