# Optimal scaling of the Metropolis-adjusted Langevin algorithm: acceptance rate 0.574

For the Metropolis-adjusted Langevin algorithm on product targets, step sizes of order dimension to the minus one third give a Langevin diffusion limit whose speed is maximized at acceptance rate 0.574.

**Theorem (Roberts–Rosenthal).** Let $f$ be a positive density on $\mathbb{R}$ with $g=\log f$ eight times continuously differentiable, $g',\dots,g^{(8)}$ of at most polynomial growth, all moments of $f$ finite, and $E_f[5g'''(X)^2-3g''(X)^3]>0$ (true for log-concave non-degenerate $f$, since then $g''\le0$). Let $\pi_d(x)=\prod_{i\le d}f(x_i)$ and run MALA with proposal $y=x+\frac{\sigma_d^2}2\nabla\log\pi_d(x)+\sigma_d\xi$, $\xi\sim N(0,I_d)$, $\sigma_d^2=\ell^2d^{-1/3}$ with $\ell>0$, started from $\pi_d$. Let $U^d_t$ be the first coordinate after $\lfloor td^{1/3}\rfloor$ steps. Then $U^d\Rightarrow U$ in the Skorokhod topology, where

$$
dU_t=\tfrac12h(\ell)\,g'(U_t)\,dt+h(\ell)^{1/2}dB_t,\qquad h(\ell)=2\ell^2\,\Phi\Bigl(-\frac{K\ell^3}2\Bigr),\qquad K=\sqrt{E_f\Bigl[\frac{5g'''(X)^2-3g''(X)^3}{48}\Bigr]},
$$

and the asymptotic acceptance rate is $a(\ell)=2\Phi(-K\ell^3/2)$. The speed $h$ is maximized at the $\ell$ with $a(\ell)\approx0.574$.

This is an equilibrium diffusion limit: in stationarity, $d^{1/3}$ iterations correspond to one unit of diffusion time, compared with $d$ for random-walk Metropolis. It does not by itself bound effective sample sizes for finite $d$ or from non-stationary starts.

## Expansion

Expand the log acceptance ratio coordinatewise in powers of $\sigma_d$: the terms of order $\sigma_d$ and $\sigma_d^2$ cancel between the target ratio and the ratio of the reverse to the forward proposal density, leaving a per-coordinate leading term of order $\sigma_d^3$ with mean of order $\sigma_d^6$. Summing over $d$ coordinates, the log acceptance ratio has aggregate mean and variance of order $d\sigma_d^6=\ell^6$, and is asymptotically $N(-K^2\ell^6/2,K^2\ell^6)$ by the central limit theorem, giving $a(\ell)=2\Phi(-K\ell^3/2)$ with $K$ computed from the third-order term. Prove convergence of generators of the sped-up first coordinate to that of the Langevin diffusion on a set of large stationary probability, and conclude by a martingale-problem argument as for random-walk Metropolis.

## Depends on

- [Optimal scaling of random-walk Metropolis: diffusion limit and acceptance rate 0.234](optimal-scaling-of-random-walk-metropolis.md)

## Proof depends on

- [Optimal scaling of random-walk Metropolis: diffusion limit and acceptance rate 0.234](optimal-scaling-of-random-walk-metropolis.md)
- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Sources

- G. O. Roberts and J. S. Rosenthal, *Optimal scaling of discrete approximations to Langevin diffusions*, Journal of the Royal Statistical Society Series B 60(1) (1998), 255–268, Theorem 1, <https://doi.org/10.1111/1467-9868.00123>.
