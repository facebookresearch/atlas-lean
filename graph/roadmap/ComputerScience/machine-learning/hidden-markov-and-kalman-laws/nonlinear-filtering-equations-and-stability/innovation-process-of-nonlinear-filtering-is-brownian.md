# Fujisaki-Kallianpur-Kunita: the innovation process of nonlinear filtering is a Brownian motion

In nonlinear filtering the observation minus the integrated filter estimate of the observation function is a Brownian motion for the observation filtration, and every observation martingale is a stochastic integral against it.

**Theorem (Fujisaki–Kallianpur–Kunita).** Let $Y_t=\int_0^th_s\,ds+W_t$, where $W$ is an $m$-dimensional Brownian motion with respect to a filtration $(\mathcal F_t)$, $h$ is $(\mathcal F_t)$-progressively measurable with $\mathbb E\int_0^T|h_s|^2ds<\infty$, and $\mathcal Y_t=\sigma(Y_s:s\le t)$ completed. Let $\hat h_s$ be a $(\mathcal Y_s)$-progressive version of $\mathbb E[h_s\mid\mathcal Y_s]$ and $I_t=Y_t-\int_0^t\hat h_s\,ds$. Then $I$ is a $(\mathcal Y_t)$-Brownian motion on $[0,T]$, and every square-integrable $(\mathcal Y_t)$-martingale $M$ has the representation $M_t=M_0+\int_0^t\eta_s^\top dI_s$ with $\eta$ $(\mathcal Y_t)$-progressive and $\mathbb E\int_0^T|\eta_s|^2ds<\infty$, even though $\sigma(I_s:s\le t)$ may be smaller than $\mathcal Y_t$.

## Expansion

$I$ is a continuous $(\mathcal Y_t)$-martingale with quadratic variation $t\,I_m$ since the drift correction has finite variation, so Lévy's characterization applies. The representation is proved by localization and transfer from Wiener measure on canonical path space by absolute continuity, combined with the martingale representation for Brownian filtrations. A good expansion adds pages for Lévy's characterization, the localization with absolute continuity with respect to Wiener measure, and the transfer of the martingale representation property.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kailath innovations theorem: the innovations of a linear filter form a white process](../linear-gaussian-filtering-and-smoothing/kalman-innovations-are-white.md)

## Sources

- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapters 2-3 (the innovation process and the filtering equations). <https://doi.org/10.1007/978-0-387-76896-0>
- M. Fujisaki, G. Kallianpur, H. Kunita, *Stochastic differential equations for the non linear filtering problem*, Osaka Journal of Mathematics 9(1):19-40, 1972. Sections 2-4.
