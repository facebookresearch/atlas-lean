# Cox-Ingersoll-Ross relation between forward and futures prices

The futures price of an asset is its risk-neutral expected terminal value, while the forward price is its forward-measure expectation; the two coincide under deterministic interest rates and otherwise differ by a covariance with the discount factor.

**Setting.** Let $\mathbb{Q}$ be an equivalent martingale measure for the money market $B$, $S_T$ an $\mathcal{F}_T$-measurable price with $S_T$ and $S_T/B_T$ in $L^1(\mathbb{Q})$, and $P(t,T)$ the zero-coupon bond price. The futures price with continuous resettlement is $G_t=\mathbb{E}_{\mathbb{Q}}[S_T\mid\mathcal{F}_t]$; the forward price is the strike making a forward contract worth zero.

**Theorem (Cox, Ingersoll and Ross 1981).** For $0\le t\le T$,

$$
F_t=\frac{\mathbb{E}_{\mathbb{Q}}\big[S_TB_t/B_T\mid\mathcal{F}_t\big]}{P(t,T)}=\mathbb{E}_{\mathbb{Q}^T}[S_T\mid\mathcal{F}_t],
$$

and at $t=0$, assuming $\mathcal F_0$ is trivial and $B_0=1$, with covariance understood as $\mathbb E[S_TB_T^{-1}]-\mathbb E[S_T]\mathbb E[B_T^{-1}]$,

$$
F_0-G_0=\frac{\operatorname{Cov}_{\mathbb{Q}}\big(S_T,\,B_T^{-1}\big)}{P(0,T)} .
$$

If the short rate is deterministic, $F_t=G_t$ for all $t$. At time $0$, under the assumptions just made, futures exceed forwards when $S_T$ is negatively correlated with the discount factor $B_T^{-1}$.

**Proof idea.** The forward formula is the change of numeraire to $P(\cdot,T)$; expanding $\mathbb{E}_{\mathbb{Q}}[S_TB_T^{-1}]=\mathbb{E}[S_T]\mathbb{E}[B_T^{-1}]+\operatorname{Cov}$ and $P(0,T)=\mathbb{E}[B_T^{-1}]$ gives the difference.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

- [Change of numeraire and the forward measure](change-of-numeraire-forward-measure.md)

## Sources

- [J. C. Cox, J. E. Ingersoll Jr. and S. A. Ross, The relation between forward prices and futures prices, Journal of Financial Economics 9 (1981), 321-346](https://doi.org/10.1016/0304-405x(81)90002-7)
