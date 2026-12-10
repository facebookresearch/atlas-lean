# Emission tax production economies and emission tax equilibrium

Use the commodities, price set $\Delta$, projections $\mathrm{proj}_k$, consumption sets, preference maps, endowments, private firms and shares of [quota production economies](quota-production-economies-and-quota-equilibrium.md), but with no government firm and no quotas. An *emission tax production economy* adds:

1. a rebate scheme $\lambda \in \mathbb{R}^\Omega_{\ge 0}$ with $\sum_\omega \lambda(\omega) = 1$, by which the government returns emission tax revenue to agents;
2. a compliance region $V = \prod_{n \le \ell} V_n$ with $V_n = \mathbb{R}_{\le 0}$ for $n \le k$, and $V_n$ equal to $\{0\}$ or $\mathbb{R}_{\le 0}$ for $n > k$;
3. an emission tax rate $t \in \mathrm{proj}_k(\Delta)$ on the first $k$ (regulated) commodities.

Total net emissions of the regulated commodities at $(x, y) \in A \times Y$ are

$$
C(x, y) = \mathrm{proj}_k\Big(\sum_{\omega} e(\omega) + \sum_j y(j) - \sum_\omega x(\omega)\Big).
$$

Agent $\omega$'s *emission tax budget set* at $(x, y, p) \in A \times Y \times \Delta$ is

$$
B^t_\omega(x, y, p) = \Big\{ z \in X_\omega : p\cdot z \le p\cdot e(\omega) + \sum_j \theta_{\omega j}\, p\cdot y(j) + \lambda(\omega)\, t\cdot C(x, y)\Big\},
$$

and the *emission tax demand set* $D^t_\omega(x, y, p)$ consists of the $z \in B^t_\omega(x, y, p)$ such that no $v \in B^t_\omega(x, y, p)$ is strictly preferred to $z$ under $P_\omega(x_{-\omega}, y, p)$.

A *$V$-compliant emission tax equilibrium* is $(\bar x, \bar y, \bar p) \in A \times Y \times \Delta$ such that:

1. $\mathrm{proj}_k(\bar p) = -t$: the tax rate is the price of emitting the regulated commodities;
2. $\bar x(\omega) \in D^t_\omega(\bar x, \bar y, \bar p)$ for every agent $\omega$;
3. $\bar y(j) \in S_j(\bar p) = \arg\max_{z \in Y_j}\bar p\cdot z$ for every firm $j$;
4. $\sum_\omega \bar x(\omega) - \sum_\omega e(\omega) - \sum_j \bar y(j)$ $\in V$.

Unlike in a quota equilibrium, total net emissions $C(\bar x, \bar y)$ are not fixed in advance: they are determined in equilibrium, and by condition 4 they are nonnegative in each regulated coordinate.

## Depends on

- [Quota production economies and quota equilibrium](quota-production-economies-and-quota-equilibrium.md)

## Proof depends on

None.

## Sources

- R. M. Anderson and H. Duanmu, "Cap-and-trade and carbon tax meet Arrow–Debreu", *Econometrica* 93(2):357–393, 2025, <https://doi.org/10.3982/ECTA22923>; version of record: Section 4, Definitions 4.1 and 4.3, Remark 4.2, the emission tax budget and demand sets, printed pp. 374–376.
