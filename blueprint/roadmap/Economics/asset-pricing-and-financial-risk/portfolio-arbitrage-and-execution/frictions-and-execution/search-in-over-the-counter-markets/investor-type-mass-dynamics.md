# Investor-type masses in an over-the-counter market with search

In the over-the-counter market of Duffie, Gârleanu and Pedersen, a continuum of investors trades a single asset. Each investor holds 0 or 1 unit of it and has a high or a low intrinsic type, which gives the four investor types $T = \{ho, hn, lo, ln\}$ ("h"/"l" for the intrinsic type, "o"/"n" for owning the asset or not). The parameters are a fraction $s \in [0, 1]$ of investors owning the asset, an intensity $\lambda \ge 0$ at which an investor contacts another investor, an intensity $\rho \ge 0$ at which an investor contacts a marketmaker, and intensities $\lambda_u, \lambda_d \ge 0$ at which an investor's intrinsic type switches from low to high and from high to low.

The *type masses* are functions $\mu_\sigma : [0, \infty) \to [0, 1]$, $\sigma \in T$, with $\mu_\sigma(t)$ the fraction of investors of type $\sigma$ at time $t$, which satisfy for all $t \ge 0$

$$\mu_{ho}(t) + \mu_{hn}(t) + \mu_{lo}(t) + \mu_{ln}(t) = 1, \qquad \mu_{ho}(t) + \mu_{lo}(t) = s,$$

and, with $\mu_m(t) = \min\{\mu_{lo}(t), \mu_{hn}(t)\}$, are differentiable with

$$\begin{aligned}
\dot\mu_{lo}(t) &= -2\lambda \mu_{hn}(t)\mu_{lo}(t) - \rho\mu_m(t) - \lambda_u \mu_{lo}(t) + \lambda_d \mu_{ho}(t),\\
\dot\mu_{hn}(t) &= -2\lambda \mu_{hn}(t)\mu_{lo}(t) - \rho\mu_m(t) + \lambda_u \mu_{ln}(t) - \lambda_d \mu_{hn}(t),\\
\dot\mu_{ho}(t) &= 2\lambda \mu_{hn}(t)\mu_{lo}(t) + \rho\mu_m(t) + \lambda_u \mu_{lo}(t) - \lambda_d \mu_{ho}(t),\\
\dot\mu_{ln}(t) &= 2\lambda \mu_{hn}(t)\mu_{lo}(t) + \rho\mu_m(t) - \lambda_u \mu_{ln}(t) + \lambda_d \mu_{hn}(t).
\end{aligned}$$

A *steady state* is a constant solution.

## Depends on

None.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>: Section 1, equations (1)–(6) and the definition of $\mu_m$ after (3); the steady state is the constant solution named in Proposition 1.
