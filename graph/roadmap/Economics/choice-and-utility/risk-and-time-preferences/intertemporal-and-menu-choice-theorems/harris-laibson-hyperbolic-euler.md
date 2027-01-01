# Harris–Laibson hyperbolic Euler relation

For quasi-hyperbolic consumers facing income risk and borrowing limits, an intrapersonal equilibrium with continuous consumption exists when present bias is mild and the income distribution is regular enough, and marginal utility obeys an Euler equation with a state-dependent effective discount factor.

**Setting.** Time is discrete. Cash on hand $x_t$ evolves as $x_{t+1}=R(x_t-c_t)+y_{t+1}$ with $0\le c_t\le x_t$, gross return $R>0$, and i.i.d. labor income $y_t$ with support in $[y_{\min},y_{\max}]$, $y_{\min}>0$, whose distribution satisfies the regularity assumptions of Harris and Laibson's existence theorem for continuous equilibria; bounded positive support alone does not suffice. Self $t$ maximizes

$$
u(c_t)+\beta\sum_{\tau=1}^{\infty}\delta^{\tau}\,\mathbb{E}_t\,u(c_{t+\tau}),\qquad0<\beta\le1,\ 0<\delta<1,
$$

with $u$ strictly increasing, strictly concave and twice continuously differentiable with relative risk aversion bounded away from $0$ and $\infty$, under the paper's impatience condition on $\delta$ and $R$.

**Theorem (Harris and Laibson 2001).** Under these hypotheses there is $\underline{\beta}<1$ such that for $\beta\in(\underline{\beta},1]$ a stationary Markov equilibrium (a sophisticated consistent plan) with continuous consumption function $c$ exists. In such an equilibrium, wherever $c(x_t)<x_t$, $c$ is differentiable along the next-period state and the continuation value may be differentiated under the expectation,

$$
u'(c(x_t))=R\,\mathbb{E}_t\Bigl[\bigl(\beta\delta\,c'(x_{t+1})+\delta\,(1-c'(x_{t+1}))\bigr)\,u'(c(x_{t+1}))\Bigr].
$$

Under the same differentiability conditions, when the borrowing constraint binds, equality is replaced by $\ge$. At $\beta=1$ this is the standard Euler equation.

## Expansion

- Write the current-value and continuation-value functions of a Markov equilibrium and their envelope relations.
- Differentiate the continuation value to show the effective discount factor $\beta\delta c'+\delta(1-c')$.
- Prove existence of a continuous, Lipschitz consumption function for $\beta$ near one by perturbing the case $\beta=1$, using the regularity of the income distribution. The contraction at $\beta=1$ alone does not give continuity for $\beta<1$: with $R=1$, $\delta=\tfrac12$, $u(c)=\sqrt c$ and income always $1$, no stationary equilibrium has continuous consumption for any $\beta<1$. In such an equilibrium a consumer with cash up to $A=(\beta\delta)^{-2}$ would spend all of it, and the slope of the continuation value would jump up at $A$. Next-period cash would then never equal $A$, although it would be $1$ for small and above $A$ for large current cash.

## Depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)
- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)

## Sources

- [Harris and Laibson (2001), Dynamic Choices of Hyperbolic Consumers, Econometrica 69](https://doi.org/10.1111/1468-0262.00225)
