# Zakai equation for the unnormalized conditional distribution

With observation noise independent of the signal, the unnormalized conditional law under the reference measure solves a linear stochastic equation whose normalization is the filter.

**Theorem (Zakai equation).** On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),P)$, let $X$ be a càdlàg Markov process in a complete separable metric space solving the martingale problem for a generator $L$ with domain $\mathcal D(L)$, let $W$ be an $m$-dimensional $(\mathcal F_t)$-Brownian motion independent of $X$, let $h$ be measurable with $\mathbb E\exp(\tfrac12\int_0^t|h(X_s)|^2ds)<\infty$ for every $t$ (Novikov's condition), and set $Y_t=\int_0^th(X_s)ds+W_t$, $\mathcal Y_t=\sigma(Y_s:s\le t)$. Let $Z_t=\exp(\int_0^th(X_s)^\top dY_s-\tfrac12\int_0^t|h(X_s)|^2ds)$ and define $\tilde P$ on $\mathcal F_t$ by $d\tilde P/dP=Z_t^{-1}$; under $\tilde P$, $Y$ is a Brownian motion independent of $X$, and $X$ has its original law. Let $\rho_t(\varphi)=\tilde{\mathbb E}[\varphi(X_t)Z_t\mid\mathcal Y_t]$. Then for every bounded $\varphi\in\mathcal D(L)$ with $L\varphi$ bounded,

$$
\rho_t(\varphi)=\pi_0(\varphi)+\int_0^t\rho_s(L\varphi)\,ds+\int_0^t\rho_s(h\varphi)^{\top}dY_s ,
$$

and the filter $\pi_t(\varphi)=\mathbb E[\varphi(X_t)\mid\mathcal Y_t]$ equals $\rho_t(\varphi)/\rho_t(1)$, with $\rho_t(1)>0$ almost surely.

## Expansion

By the Kallianpur–Striebel formula, $\pi_t$ is the normalization of $\rho_t$. Applying Itô's formula to $\varphi(X_t)Z_t$, using that $X$ solves the martingale problem and that $Z$ solves $dZ=Zh^\top dY$, and conditioning on $\mathcal Y_t$ under $\tilde P$, where $X$ and $Y$ are independent, yields the linear equation. Independence of $W$ and $X$ is essential: correlated signal and observation noise leads to a different Zakai equation. A good expansion adds pages for the reference measure change, the conditioning of stochastic integrals on the observation filtration, and the Kallianpur–Striebel normalization.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kallianpur-Striebel formula: the nonlinear filter as a Bayes formula on path space](kallianpur-striebel-formula.md)

## Sources

- M. Zakai, *On the optimal filtering of diffusion processes*, Zeitschrift fur Wahrscheinlichkeitstheorie und Verwandte Gebiete 11(3):230-243, 1969. Main theorem. <https://doi.org/10.1007/BF00536382>
- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapter 3 (the Zakai equation). <https://doi.org/10.1007/978-0-387-76896-0>
