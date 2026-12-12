# Harris–Laibson hyperbolic Euler relation

For quasi-hyperbolic consumers facing income risk and borrowing limits, an intrapersonal equilibrium with continuous consumption exists when present bias is mild, and marginal utility obeys an Euler equation with a state-dependent effective discount factor.

**Setting.** Time is discrete. Cash on hand $x_t$ evolves as $x_{t+1}=R(x_t-c_t)+y_{t+1}$ with $0\le c_t\le x_t$, gross return $R>0$, and i.i.d. labor income $y_t$ with support in $[y_{\min},y_{\max}]$, $y_{\min}>0$. Self $t$ maximizes

$$
u(c_t)+\beta\sum_{\tau=1}^{\infty}\delta^{\tau}\,\mathbb{E}_t\,u(c_{t+\tau}),\qquad0<\beta\le1,\ 0<\delta<1,
$$

with $u$ strictly increasing, strictly concave and twice continuously differentiable with relative risk aversion bounded away from $0$ and $\infty$, under the paper's impatience condition on $\delta$ and $R$.

**Theorem (Harris and Laibson 2001).** There is $\underline{\beta}<1$ such that for $\beta\in(\underline{\beta},1]$ a stationary Markov equilibrium (a sophisticated consistent plan) with continuous consumption function $c$ exists, and wherever $c(x_t)<x_t$ and $c$ is differentiable along the next-period state,

$$
u'(c(x_t))=R\,\mathbb{E}_t\Bigl[\bigl(\beta\delta\,c'(x_{t+1})+\delta\,(1-c'(x_{t+1}))\bigr)\,u'(c(x_{t+1}))\Bigr].
$$

When the borrowing constraint binds, equality is replaced by $\ge$. At $\beta=1$ this is the standard Euler equation.

## Expansion

- Write the current-value and continuation-value functions of a Markov equilibrium and their envelope relations.
- Differentiate the continuation value to show the effective discount factor $\beta\delta c'+\delta(1-c')$.
- Prove existence of a continuous, Lipschitz consumption function for $\beta$ near one by perturbing the contraction at $\beta=1$.

## Depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)
- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

- [Sophisticated consistent plan](sophisticated-consistent-plan.md)

## Sources

- [Harris and Laibson (2001), Dynamic Choices of Hyperbolic Consumers, Econometrica 69](https://doi.org/10.1111/1468-0262.00225)
