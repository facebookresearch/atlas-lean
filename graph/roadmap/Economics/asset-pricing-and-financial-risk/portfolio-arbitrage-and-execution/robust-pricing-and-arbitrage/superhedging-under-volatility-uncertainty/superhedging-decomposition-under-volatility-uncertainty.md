# Superhedging decomposition under volatility uncertainty

In the [volatility uncertainty setting](volatility-uncertainty-and-stability-under-pasting.md), under the standing assumption, let $X \in \mathcal H$ and let $\mathcal E(X)$ be its [càdlàg nonlinear martingale](cadlag-nonlinear-martingale-under-volatility-uncertainty.md). There are an $\mathbb F$-predictable process $Z^X$ with $\int_0^T |Z^X_s|^2\,d\langle B\rangle_s < \infty$ quasi surely and, for each $P \in \mathcal P$, a process $K^P$, predictable for the $P$-augmentation of $\mathbb F$, with càdlàg nondecreasing paths and $E_P|K^P_T| < \infty$, such that for every $P \in \mathcal P$

$$\mathcal E_t(X) = \mathcal E_0(X) + \int_0^t Z^X_s\,dB_s - K^P_t, \qquad 0 \le t \le T, \quad P\text{-almost surely},$$

with the stochastic integral taken under $P$. $Z^X$ is unique up to sets that are $ds \times P$-null for all $P \in \mathcal P$, and $K^P$ is unique up to $P$-evanescence. In particular, the initial capital $\mathcal E_0(X)$ and the strategy $Z^X$ superhedge $X$ under every $P \in \mathcal P$.

## Depends on

- [The càdlàg nonlinear martingale under volatility uncertainty](cadlag-nonlinear-martingale-under-volatility-uncertainty.md)

## Proof route

Under each $P$, the Doob–Meyer decomposition of the supermartingale $\mathcal E(X)$ and the predictable representation property of $(P, B)$ give $\mathcal E(X) = \mathcal E_0(X) + \int Z^P\,dB - K^P$. The density $Z^P$ is identified through the covariation $\langle \mathcal E(X), B\rangle^P$, which can be written by pathwise constructions of stochastic integrals that do not depend on $P$; this yields one process $Z^X$ serving all $P$.

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 4.3, Lemma 4.4 and Proposition 4.11 with its proof.
