# Optimal Scaling of MALA: Step d^{-1/3} and Acceptance 0.574

For the Metropolis-adjusted Langevin algorithm on high-dimensional product targets, the proposal variance must scale like $d^{-1/3}$ for a nondegenerate diffusion limit, and the limiting speed is maximized at acceptance rate about $0.574$.

Let $f = e^{g}$ be a positive probability density on $\mathbb{R}$ with $g \in C^8(\mathbb{R})$, $g'$ Lipschitz, the derivatives $g', \dots, g^{(8)}$ bounded by a polynomial, and $f$ having finite moments of all orders. Let

$$
K = \sqrt{\mathbb{E}_f\!\left[\frac{5\,g'''(X)^2 - 3\,g''(X)^3}{48}\right]}
$$

and assume the expectation is positive. For $d \ge 1$ let $\pi_d(x) = \prod_{i=1}^d f(x_i)$ and $\sigma_d^2 = \ell^2 d^{-1/3}$ with $\ell > 0$. MALA proposes $Y = X_n + \frac{\sigma_d^2}{2}\nabla\log\pi_d(X_n) + \sigma_d Z_{n+1}$ with i.i.d. $Z_n \sim N(0,I_d)$ and accepts with the Metropolis-Hastings probability for this Gaussian proposal. Start at $X_0 \sim \pi_d$ and let $U^d_t = X_{\lfloor t d^{1/3}\rfloor, 1}$.

Then, as $d\to\infty$, $U^d$ converges weakly in $D([0,\infty);\mathbb{R})$ to the stationary Langevin diffusion

$$
dU_t = \frac{\mathfrak{h}(\ell)}{2}\,g'(U_t)\,dt + \sqrt{\mathfrak{h}(\ell)}\,dB_t, \qquad U_0 \sim f, \qquad \mathfrak{h}(\ell) = 2\ell^2\,\Phi\!\left(-\frac{K\ell^3}{2}\right),
$$

and the expected acceptance rate converges to $a(\ell) = 2\Phi(-K\ell^3/2)$. If instead $\sigma_d^2 = \ell^2 d^{-\alpha}$, the expected acceptance rate tends to $0$ for $0 \le \alpha < 1/3$ and to $1$ for $\alpha > 1/3$. The speed $\mathfrak{h}$ has a unique maximizer $\ell^*$, at which $a(\ell^*) = 2\Phi(-u^*) \approx 0.574$, where $u^* \approx 0.5625$ is the unique positive root of $2\Phi(-u) = 3u\,\varphi(u)$ with $\varphi = \Phi'$, independently of $f$.

## Context

Together with the random-walk 0.234 rule, this gives the standard tuning target for Langevin-proposal Monte Carlo, used in Brownian-dynamics-based sampling and Bayesian computation. It shows that gradient information reduces the dimension dependence of the cost from $d$ to $d^{1/3}$.

## Depends on

None.

## Proof depends on

- [Roberts-Gelman-Gilks Optimal Acceptance Rate 0.234](rwm-optimal-acceptance-0234.md)

## Expansion

Expand the log Metropolis-Hastings ratio for one coordinate in powers of $\sigma_d$: because the Langevin proposal is exact to second order, the terms of order $\sigma_d^2$ and $\sigma_d^4$ cancel in mean and the first nonvanishing fluctuation is of order $\sigma_d^3$, with coefficient whose variance is $K^2$ up to normalization. Summing over $d$ coordinates with $\sigma_d^3 \sim d^{-1/2}$ gives a Gaussian limit $N(-K^2\ell^6/2, K^2\ell^6)$ for the log ratio, hence the acceptance rate $2\Phi(-K\ell^3/2)$, while other exponents make the variance tend to $0$ or $\infty$. Generator convergence for the first coordinate, as in the random-walk case, gives the diffusion limit via the Ethier-Kurtz theorem. The optimization substitutes $u = K\ell^3/2$ and maximizes $u^{2/3}\Phi(-u)$. Prerequisites include high-order Taylor expansions with polynomial moment control, the Lindeberg central limit theorem, and generator convergence in the Skorokhod topology.

## Sources

- [G. O. Roberts, J. S. Rosenthal, Optimal scaling of discrete approximations to Langevin diffusions, J. R. Stat. Soc. B 60 (1998) 255-268](https://doi.org/10.1111/1467-9868.00123)
