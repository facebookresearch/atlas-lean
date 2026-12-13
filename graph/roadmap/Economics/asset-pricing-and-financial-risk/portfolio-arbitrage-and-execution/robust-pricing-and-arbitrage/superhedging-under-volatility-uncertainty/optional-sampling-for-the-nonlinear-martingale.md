# Optional sampling for the nonlinear martingale

In the [volatility uncertainty setting](volatility-uncertainty-and-stability-under-pasting.md), under the standing assumption, let $X \in \mathcal H$, let $\mathcal E(X)$ be the [càdlàg nonlinear martingale](cadlag-nonlinear-martingale-under-volatility-uncertainty.md) of $X$, and let $0 \le \sigma \le \tau \le T$ be $\mathbb F$-stopping times. Then $P$-almost surely for every $P \in \mathcal P$,

$$\mathcal E_\sigma(X) = \operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F_\sigma, P)} E_{P'}[\mathcal E_\tau(X) \mid \mathcal F_\sigma],$$

and in particular

$$\mathcal E_\sigma(X) = \operatorname*{ess\,sup}^P_{P' \in \mathcal P(\mathcal F_\sigma, P)} E_{P'}[X \mid \mathcal F_\sigma].$$

Moreover, for each $P \in \mathcal P$ there are $P_n \in \mathcal P(\mathcal F_\sigma, P)$ with $\mathcal E_\sigma(X) = \lim_n E_{P_n}[X \mid \mathcal F_\sigma]$, an increasing limit $P$-almost surely.

## Depends on

- [The càdlàg nonlinear martingale under volatility uncertainty](cadlag-nonlinear-martingale-under-volatility-uncertainty.md)

## Proof route

The inequality $\ge$ is the classical optional sampling theorem for the supermartingale $\mathcal E(X)$ under each $P' \in \mathcal P(\mathcal F_\sigma, P)$. For $\le$, approximate $\sigma$ from above by stopping times $\sigma_n$ on dyadic grids with finitely many values, use the representation at finitely-valued stopping times obtained from stability under pasting, and pass to the limit with the backward supermartingale convergence theorem; general $\sigma$ follow by approximation.

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 4.2, Theorem 4.10 and its proof.
