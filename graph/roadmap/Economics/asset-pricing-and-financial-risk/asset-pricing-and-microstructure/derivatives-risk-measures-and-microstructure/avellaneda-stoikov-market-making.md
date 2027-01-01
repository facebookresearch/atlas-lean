# Avellaneda-Stoikov optimal market-making quotes

A CARA dealer quoting around a Brownian mid-price with exponentially decaying fill intensities sets quotes at reservation prices shifted by a constant markup; the frozen-inventory approximation gives an inventory-skewed reservation price and an explicit spread.

**Setting.** The mid-price is $S_t=s+\sigma W_t$, $\sigma>0$, on $[0,T]$. The dealer posts ask $S_t+\delta^a_t$ and bid $S_t-\delta^b_t$; fills at the ask and at the bid are separate point processes without simultaneous jumps, with predictable intensities $\lambda(\delta^a_t)$ and $\lambda(\delta^b_t)$ conditional on the whole past, where $\lambda(\delta)=Ae^{-k\delta}$, $A,k>0$. The offsets $\delta^a,\delta^b$ are unrestricted real numbers, chosen by admissible controls: predictable ones for which the expected utility below is well defined. Inventory $q_t\in\mathbb{Z}$ and cash $x_t$ change by one unit at the quoted price per fill. The dealer maximizes $\mathbb{E}[-\exp(-\gamma(x_T+q_TS_T))]$, $\gamma>0$. Write the value function as $-\exp(-\gamma(x+\theta(t,s,q)))$ and define reservation ask and bid prices $r^a=\theta(t,s,q)-\theta(t,s,q-1)$ and $r^b=\theta(t,s,q+1)-\theta(t,s,q)$.

**Theorem (Avellaneda and Stoikov 2008).** If the value function is smooth, the optimal quotes satisfy

$$
\delta^a=r^a-s+\frac{1}{\gamma}\ln\Big(1+\frac{\gamma}{k}\Big),\qquad \delta^b=s-r^b+\frac{1}{\gamma}\ln\Big(1+\frac{\gamma}{k}\Big).
$$

Under the frozen-inventory approximation $\theta(t,s,q)=qs-\tfrac12\gamma\sigma^2q^2(T-t)$, the quotes are centered at the reservation price $r(t,s,q)=s-q\gamma\sigma^2(T-t)$, and the total spread is

$$
\delta^a+\delta^b=\gamma\sigma^2(T-t)+\frac{2}{\gamma}\ln\Big(1+\frac{\gamma}{k}\Big).
$$

## Expansion

- Derive the Hamilton-Jacobi-Bellman equation with jump terms for fills and reduce it by the exponential ansatz.
- Maximize $\lambda(\delta)\big(1-e^{-\gamma(s+\delta-r^a)}\big)$ in $\delta$ to get the first-order conditions for both sides.
- Compute the frozen-inventory value function exactly, then insert it into the reservation prices to obtain $r$ and the spread.

## Depends on

None.

## Proof depends on

None.

## Sources

- [M. Avellaneda and S. Stoikov, High-frequency trading in a limit order book, Quantitative Finance 8 (2008), 217-224](https://doi.org/10.1080/14697680701381228)
