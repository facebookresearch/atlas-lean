# Benes filter: an exactly finite-dimensional nonlinear filter

For scalar diffusions whose drift satisfies a Riccati-type identity, the unnormalized filter given linear observations is an explicit exponential tilt of a Gaussian with finitely many sufficient statistics, so the nonlinear filter is exactly finite-dimensional.

**Theorem (Beneš filter).** Let $dX_t=f(X_t)\,dt+dV_t$, $X_0=x_0$, and $dY_t=X_t\,dt+dW_t$ on $\mathbb R$, with independent standard Brownian motions $V,W$, where $f\in C^1(\mathbb R)$ satisfies, for constants $a\ge0$ and $b,c\in\mathbb R$,

$$
f'(x)+f(x)^2=a x^2+b x+c\qquad\text{for all }x ,
$$

and the diffusion is non-explosive. Let $F(x)=\int_0^xf(u)\,du$ and let $\theta=\sqrt{a+1}$. For $t>0$ the conditional law of $X_t$ given $\mathcal Y_t$ has a density proportional to

$$
\exp\big(F(x)\big)\exp\Big(-\frac{(x-\mu_t)^2}{2\sigma_t^2}\Big),
$$

where $\sigma_t^2=\tanh(\theta t)/\theta$ solves $\dot\sigma^2=1-\theta^2\sigma^4$ with $\sigma_0^2=0$, and $\mu_t$ solves the linear equation $d\mu_t=-\theta^2\sigma_t^2\mu_t\,dt-\tfrac b2\sigma_t^2\,dt+\sigma_t^2\,dY_t$ with $\mu_0=x_0$. Normalizing in $x$ gives the conditional density. Examples include $f(x)=\tanh(x)$ and $f(x)=\alpha x$.

## Expansion

Under the reference measure, the Girsanov factor of the signal drift contains $\exp(F(X_t)-F(x_0)-\tfrac12\int_0^t(f'+f^2)(X_s)ds)$, so the unnormalized filter is $e^{F(x)}u(t,x)$ where, by the Zakai equation, $u$ solves $du=\big(\tfrac12u_{xx}-\tfrac12(ax^2+bx+c)u\big)dt+xu\,dY_t$, a Zakai equation for a Brownian signal with quadratic potential $\tfrac12(ax^2+bx+c)$. The Gaussian ansatz $u\propto\exp(-rx^2/2+sx)$ gives $\dot r=a+1-r^2$ and $ds=(-rs-b/2)dt+dY$; with $\sigma^2=1/r$ and $\mu=s/r$ these are the displayed equations, the term $-b/2$ coming from the linear part of the potential, with $\mu_0=x_0$ from the heat kernel at the initial point. A good expansion adds pages for the Girsanov change of the signal drift, the Beneš condition, the transformed Zakai equation and the Gaussian ansatz.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kallianpur-Striebel formula: the nonlinear filter as a Bayes formula on path space](kallianpur-striebel-formula.md)
- [Zakai equation for the unnormalized conditional distribution](zakai-equation-for-the-unnormalized-filter.md)

## Sources

- V. E. Benes, *Exact finite-dimensional filters for certain diffusions with nonlinear drift*, Stochastics 5(1-2):65-92, 1981. Main theorem. <https://doi.org/10.1080/17442508108833174>
- A. Bain, D. Crisan, *Fundamentals of Stochastic Filtering*, Stochastic Modelling and Applied Probability 60, Springer, 2009. Chapter 6 (the Benes filter). <https://doi.org/10.1007/978-0-387-76896-0>
