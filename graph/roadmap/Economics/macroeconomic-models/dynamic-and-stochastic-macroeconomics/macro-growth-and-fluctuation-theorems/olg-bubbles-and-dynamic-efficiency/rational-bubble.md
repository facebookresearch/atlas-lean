# Rational bubble

A rational bubble is the nonnegative part of an asset's price above the present value of dividends at equilibrium state prices. Its state-price-deflated value satisfies a conditional pricing recursion and is a martingale if it is integrable, for example if $\mathbb{E}[\pi_0q_0]<\infty$ in the notation below; in a deterministic economy it grows at the gross interest factor.

**Setting.** Dates are $t=0,1,2,\dots$ with information described by a filtration. An asset pays dividends $d_t\ge0$ and trades ex-dividend at price $q_t\ge0$. A strictly positive adapted state-price process $(\pi_t)$ prices the asset without arbitrage:

$$
\pi_t q_t=\mathbb{E}_t\left[\pi_{t+1}\left(q_{t+1}+d_{t+1}\right)\right],\qquad t\ge0.
$$

In the deterministic case $\pi_{t+1}/\pi_t=1/R_{t+1}$ with gross interest rate $R_{t+1}>0$.

**Definition (Fundamental value and bubble).** The fundamental value and the bubble at date $t$ are

$$
f_t=\frac{1}{\pi_t}\,\mathbb{E}_t\left[\sum_{s=t+1}^{\infty}\pi_s d_s\right],\qquad b_t=q_t-f_t .
$$

Iterating the pricing equation $T-t$ times gives $\pi_t q_t=\mathbb{E}_t[\sum_{s=t+1}^{T}\pi_s d_s]+\mathbb{E}_t[\pi_T q_T]$; since $q_T\ge0$, monotone convergence shows that $f_t\le q_t$ is finite, that $b_t=\lim_{T\to\infty}\mathbb{E}_t[\pi_T q_T]/\pi_t\ge0$, and that $\pi_t b_t=\mathbb{E}_t[\pi_{t+1}b_{t+1}]$. The asset carries a rational bubble if $b_t>0$ on an event of positive probability. In the deterministic case $b_{t+1}=R_{t+1}b_t$. A pure bubble (such as fiat money) has $d\equiv0$, so $f\equiv0$ and $b_t=q_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Tirole (1985), Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1499-1528](https://doi.org/10.2307/1913232)
- [Santos and Woodford (1997), Rational Asset Pricing Bubbles, Econometrica 65(1), 19-57](https://doi.org/10.2307/2171812)
