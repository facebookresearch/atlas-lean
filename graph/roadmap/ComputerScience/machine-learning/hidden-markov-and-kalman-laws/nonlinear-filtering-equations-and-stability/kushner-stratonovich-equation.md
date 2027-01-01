# Kushner-Stratonovich equation for the normalized nonlinear filter

The normalized conditional law of a Markov signal observed in white noise solves a nonlinear stochastic equation: its drift is the signal generator, and its noise term is the conditional covariance with the observation function times the innovation.

**Theorem (Kushner–Stratonovich equation).** Let $X$ be a càdlàg Markov process in a complete separable metric space $S$ solving the martingale problem for a generator $L$ with domain $\mathcal D(L)$, let $W$ be an $m$-dimensional Brownian motion independent of $X$, let $h:S\to\mathbb R^m$ be measurable with $\mathbb E\int_0^t|h(X_s)|^2ds<\infty$ for all $t$, and let $Y_t=\int_0^th(X_s)\,ds+W_t$. Let $\pi_t$ be the conditional law of $X_t$ given $\mathcal Y_t=\sigma(Y_s:s\le t)$. Then for every bounded $\varphi\in\mathcal D(L)$ with $L\varphi$ bounded,

$$
\pi_t(\varphi)=\pi_0(\varphi)+\int_0^t\pi_s(L\varphi)\,ds+\int_0^t\big(\pi_s(h\varphi)-\pi_s(h)\pi_s(\varphi)\big)^{\top}\big(dY_s-\pi_s(h)\,ds\big).
$$

## Expansion

Using the innovation process $I_t=Y_t-\int_0^t\pi_s(h)ds$, which is a Brownian motion, every square-integrable observation martingale is a stochastic integral against $I$. Identifying the integrand by computing the covariation of $\pi_t(\varphi)$ with $I$ gives the equation. Alternatively it follows from the Zakai equation and Itô's formula for the ratio $\rho_t(\varphi)/\rho_t(1)$. A good expansion adds pages for the martingale problem of the signal, the innovation martingale representation and the derivation from the Zakai equation.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Fujisaki-Kallianpur-Kunita: the innovation process of nonlinear filtering is a Brownian motion](innovation-process-of-nonlinear-filtering-is-brownian.md)
- [Zakai equation for the unnormalized conditional distribution](zakai-equation-for-the-unnormalized-filter.md)

## Sources

- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapter 3 (the filtering equations; the Kushner-Stratonovich equation). <https://doi.org/10.1007/978-0-387-76896-0>
- H. J. Kushner, *On the differential equations satisfied by conditional probability densities of Markov processes, with applications*, Journal of the SIAM Series A Control 2(1):106-119, 1964. Main equations (Sections 2-3). <https://doi.org/10.1137/0302009>
