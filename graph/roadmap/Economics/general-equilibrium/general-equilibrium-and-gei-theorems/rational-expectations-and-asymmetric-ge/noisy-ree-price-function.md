# Noisy rational expectations price function

A noisy rational expectations price function maps traders' private signals and unobserved noise to prices so that, when each trader conditions on her own signal and on the observed price, optimal demands clear markets almost surely. With degenerate noise it is a classical rational expectations equilibrium.

**Setting.** All random variables live on a probability space $(\Omega,\mathcal{F},\mu)$, and signal, noise and outcome spaces are standard Borel, so regular conditional distributions exist. There is a finite set $I$ of traders and $L\ge 2$ commodities; prices lie in the open simplex $\Delta^\circ=\{p\in\mathbb{R}^L_{++}:\sum_{\ell}p_\ell=1\}$. Trader $i$ observes a private signal $s_i:\Omega\to S_i$, has a $\sigma(s_i)$-measurable endowment $e_i$, a closed convex consumption set $X_i\subseteq\mathbb{R}^L$ and a jointly measurable state-dependent utility $u_i:X_i\times\Omega\to\mathbb{R}$ with an integrable envelope on the random budget set: for each candidate price function under consideration, there is $M_i\in L^1(\mu)$ such that $|u_i(x,\omega)|\le M_i(\omega)$ for every affordable $x\in X_i$ at almost every $\omega$. Unobserved noise $\varepsilon:\Omega\to E$ determines the net supply $z(\varepsilon)$ of noise traders, with $z:E\to\mathbb{R}^L$ measurable. Write $s=(s_i)_{i\in I}$.

**Definition (Noisy rational expectations price function).** A measurable map $\phi:\prod_{i\in I}S_i\times E\to\Delta^\circ$ is a noisy rational expectations price function if there are random demands $x_i:\Omega\to X_i$ such that, with $P=\phi(s,\varepsilon)$ and $\mathcal{G}_i=\sigma(s_i,P)$, each $x_i$ is $\mathcal{G}_i$-measurable with $P\cdot x_i\le P\cdot e_i$ almost surely, each $x_i$ is optimal, in the sense that for every $\mathcal{G}_i$-measurable $y_i:\Omega\to X_i$ with $P\cdot y_i\le P\cdot e_i$ almost surely

$$
\mathbb{E}\big[u_i(x_i,\cdot)\mid\mathcal{G}_i\big]\ \ge\ \mathbb{E}\big[u_i(y_i,\cdot)\mid\mathcal{G}_i\big]\qquad\mu\text{-almost surely},
$$

and markets clear:

$$
\sum_{i\in I}\big(x_i-e_i\big)=z(\varepsilon)\qquad\mu\text{-almost surely}.
$$

The price function is fully revealing if $\sigma(s)\subseteq\mathcal{G}_i$ up to $\mu$-null sets for every $i$, and partially revealing if it is not fully revealing but $P$ is not independent of $s$.

**Remarks.** When $E$ is a single point and $z=0$ this is the noiseless rational expectations equilibrium of Radner and Allen. In one-asset CARA-normal markets the price is a scalar, demand is the risky holding, the riskless asset absorbs the budget constraint, and the equilibria studied are linear: $P$ is an affine function of a statistic $\sum_i s_i-k\,z$ with a constant $k>0$. With a continuum of traders the sum becomes an integral against the population measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hellwig, M. F. (1980). [On the aggregation of information in competitive markets, *Journal of Economic Theory* 22, 477-498](https://doi.org/10.1016/0022-0531(80)90056-3).
- Radner, R. (1979). [Rational expectations equilibrium: generic existence and the information revealed by prices, *Econometrica* 47, 655-678](https://doi.org/10.2307/1910413).
- Allen, B. (1981). [Generic existence of completely revealing equilibria for economies with uncertainty when prices convey information, *Econometrica* 49, 1173-1199](https://doi.org/10.2307/1912749).
