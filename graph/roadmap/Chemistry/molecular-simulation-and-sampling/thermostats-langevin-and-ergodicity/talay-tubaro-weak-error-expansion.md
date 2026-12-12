# Talay-Tubaro Expansion of the Weak Error

For an ergodic diffusion discretized by a weak-order-$p$ scheme with step $h$, the long-time average of a smooth observable along the scheme differs from its invariant-measure average by $C h^p + O(h^{p+1})$ with an explicit constant, which justifies Richardson extrapolation in the step size.

Let $b \in C^\infty(\mathbb{R}^d;\mathbb{R}^d)$ and $\sigma \in C^\infty(\mathbb{R}^d;\mathbb{R}^{d\times d})$ have bounded derivatives of all orders, assume uniform ellipticity $\sigma\sigma^\top(x) \ge \kappa I_d$ for some $\kappa > 0$ and all $x$, and assume the dissipativity condition $\langle b(x), x\rangle \le -c|x|^2$ for some $c > 0$ and all $|x| \ge R$. Then $dX_t = b(X_t)dt + \sigma(X_t)dW_t$ has generator $\mathcal{L}$ and a unique invariant probability measure $\mu$. Let $u(t,x) = \mathbb{E}f(X_t^x)$ for smooth $f$ with polynomially growing derivatives.

Let $(\bar X_n)$ be a one-step scheme with step $h > 0$, of weak order $p \ge 1$ in the sense that there is a linear differential operator $\mathcal{R}$ with coefficients of polynomial growth such that, for smooth $\phi$ with polynomially growing derivatives,

$$
\mathbb{E}\,\phi(\bar X_1) \big|_{\bar X_0 = x} = \mathbb{E}\,\phi(X_h^x) + h^{p+1}\mathcal{R}\phi(x) + O(h^{p+2}),
$$

with remainder bounded by a polynomial in $|x|$ uniformly for small $h$ (for example the Euler scheme with $p = 1$, or the second-order schemes of the source with $p = 2$). Assume the scheme is ergodic for all small $h$ with invariant probability measure $\mu_h$ having moments bounded uniformly in $h$. Then for every such $f$ and every initial condition, almost surely

$$
\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N f(\bar X_n) = \int f\,d\mu_h = \int f\,d\mu + C_f\,h^p + O(h^{p+1}), \qquad C_f = \int_0^\infty\!\!\int_{\mathbb{R}^d}\mathcal{R}\,u(t,\cdot)(x)\,\mu(dx)\,dt .
$$

Consequently the Richardson combination $\frac{2^p A(h/2) - A(h)}{2^p - 1}$, with $A(h) = \int f\,d\mu_h$, equals $\int f\,d\mu + O(h^{p+1})$.

## Context

This expansion is the standard tool for quantifying and removing time-step bias in long Langevin and Brownian dynamics simulations of molecular systems. It underlies modern analyses of thermostat integrators such as BAOAB.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $g = \int_0^\infty(u(t,\cdot) - \int f\,d\mu)\,dt$ solve the Poisson equation $-\mathcal{L}g = f - \int f\,d\mu$; exponential decay of derivatives of $u$ in $t$, from ellipticity and dissipativity, makes $g$ smooth with polynomial growth. Integrating the one-step identity against $\mu_h$ and using its invariance gives $\int(e^{h\mathcal{L}}g - g)\,d\mu_h = -h^{p+1}\int\mathcal{R}g\,d\mu_h + O(h^{p+2})$. Expanding $e^{h\mathcal{L}}g - g = h\mathcal{L}g + O(h^2)$ and replacing $\mu_h$ by $\mu$ in the leading term yields $\int(f - \int f\,d\mu)\,d\mu_h = h^p\int\mathcal{R}g\,d\mu + O(h^{p+1})$, which equals $C_f h^p$ because $\mathcal{R}$ annihilates constants. The almost sure limit is the ergodic theorem for the scheme. Prerequisites include derivative estimates for Kolmogorov backward equations, solvability of Poisson equations on $\mathbb{R}^d$, and ergodicity with uniform moment bounds for the discrete chains.

## Sources

- [D. Talay, L. Tubaro, Expansion of the global error for numerical schemes solving stochastic differential equations, Stoch. Anal. Appl. 8 (1990) 483-509](https://doi.org/10.1080/07362999008809220)
