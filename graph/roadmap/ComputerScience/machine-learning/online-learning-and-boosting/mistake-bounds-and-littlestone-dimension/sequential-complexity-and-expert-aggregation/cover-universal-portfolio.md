# Cover's universal portfolio

Cover's universal portfolio, which averages all constant-rebalanced portfolios uniformly, achieves logarithmic wealth within $(m-1)\ln(T+1)$ of the best constant-rebalanced portfolio in hindsight, for every market sequence.

**Theorem (universal portfolio).** Let $m \ge 2$ assets have price-relative vectors $x_1, \dots, x_T \in (0, \infty)^m$ (the ratios of closing to opening prices in each period). For a portfolio $b$ in the simplex $\Delta_m$, the constant-rebalanced portfolio has wealth $S_T(b) = \prod_{t=1}^{T} \langle b, x_t \rangle$; let $S_T^* = \max_{b \in \Delta_m} S_T(b)$. The universal portfolio invests at time $t$ in

$$
\hat b_t = \frac{\int_{\Delta_m} b \, S_{t-1}(b) \, db}{\int_{\Delta_m} S_{t-1}(b) \, db},
$$

with $db$ the uniform measure on $\Delta_m$ and $S_0 \equiv 1$, and its wealth equals $\hat S_T = \int_{\Delta_m} S_T(b) \, db \big/ \int_{\Delta_m} db$. Then for every $T$ and every sequence $x_1, \dots, x_T$,

$$
\frac{\hat S_T}{S_T^*} \ge \frac{1}{(T + 1)^{m - 1}}, \qquad \text{equivalently} \qquad \frac1T \ln S_T^* - \frac1T \ln \hat S_T \le \frac{(m-1) \ln(T+1)}{T} .
$$

In particular the universal portfolio's exponential growth rate asymptotically matches that of the best constant-rebalanced portfolio in hindsight, with no statistical assumption on prices.

## Expansion

The wealth of the universal portfolio is the average of $S_T(b)$ over the simplex, by induction on $t$. The lower bound compares this average with its maximum by bounding below the uniform measure of the set of portfolios near $b^*$ that retain a $(1 - \frac{1}{T+1})^{T}$-type fraction of $S_T^*$, using the multiplicative structure of $S_T$; a Dirichlet-prior refinement gives the sharper constant. Pages needed: constant-rebalanced portfolios and their wealth, the averaging identity for the universal portfolio, the volume lower bound on the simplex, and the growth-rate corollary.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. M. Cover, *Universal portfolios*, Mathematical Finance 1(1), 1-29, 1991, main wealth-ratio theorem for the universal portfolio. <https://doi.org/10.1111/j.1467-9965.1991.tb00002.x>
- T. M. Cover and E. Ordentlich, *Universal portfolios with side information*, IEEE Transactions on Information Theory 42(2), 348-363, 1996, finite-horizon wealth-ratio bound. <https://doi.org/10.1109/18.485708>
