# Payments economy with bankers and money

**Time and agents.** Time is $t \in \mathbb T = \{0, 1, \dots\}$, each period divided into two subperiods. There are three types of infinitely lived agents,
bankers, consumers and producers, $i \in \{B, C, P\}$, each a continuum $[0, 1]$.

**Goods.** In the first subperiod producers can produce good 1, consumed only by consumers, with a linear technology, before any trade. In the
second subperiod every agent can produce good 2, consumed by all, with a linear technology. Goods do not last across periods, but within a period a
producer can turn each unit of unsold good 1 into $\underline\kappa \in \mathbb R_+$ units of good 2.

**Money.** Money is durable and intrinsically useless. Its stock at the start of period $t$ is $M_t$, with $M_0 > 0$ held equally by consumers, and
$M_{t+1} = \mu M_t$ with $\mu > 0$, through lump-sum transfers $T^m_t$ to consumers in the second subperiod.

**Frictions and trade.**

- Consumers cannot commit, and producers cannot enforce their promises. Bankers can enforce consumers' promises and can commit to pay
    producers. Consumers issue bonds through bankers in the first subperiod, each a claim to one unit of good 2 delivered in the second
    subperiod of the same period.

- In the second subperiod, all agents trade good 2 and money in a spot Walrasian market.
- In the first subperiod, two spot Walrasian markets operate: a goods market for good 1 against money, and a bond market for bonds against
    money.
    - All bankers trade in the bond market competitively.
    - All consumers trade in the goods market, and reach the bond market through a randomly chosen banker, to whom they make a
        take-it-or-leave-it offer in bonds and money.
    - All producers trade in the goods market. With probability $\alpha \in [0, 1]$ in each period, a producer contacts a banker. The pair then
        negotiates the bonds and money the banker trades for the producer in the bond market, and a fee in good 2 paid in the second
        subperiod, by Nash bargaining with producer bargaining power $\theta \in [0, 1]$.

**Preferences.** An agent of type $i$ maximizes

$$\mathbb E^i_0\sum_{t\ge0}\beta^t\bigl[u(y_{it})\mathbb I_{\{i=C\}} - \kappa y_{it}\mathbb I_{\{i=P\}} + v(x_t) - h_t\bigr],$$

with $\beta \in (0, 1)$, where $y_{it}$ is consumption ($i = C$) or production ($i = P$) of good 1, $x_t$ consumption of good 2, $h_t$ labor in the second
subperiod, and $\kappa > 0$ the producer's marginal cost of good 1. The source assumes

$$u'' < u(0) = 0 < u',\qquad v'' \le v(0) = 0 < v',\qquad \underline\kappa < \kappa,$$

and that there are $x^\star, y^\star > 0$ with $v'(x^\star) = 1$ and $u'(y^\star) = \kappa$. For $\varphi \ge 0$ it writes $D(\varphi) = u'^{-1}(\varphi)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 3.1 (pp.1181–1183).
