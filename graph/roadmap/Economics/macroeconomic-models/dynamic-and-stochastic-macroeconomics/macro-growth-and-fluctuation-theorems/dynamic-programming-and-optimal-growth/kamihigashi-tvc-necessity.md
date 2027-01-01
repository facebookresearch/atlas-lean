# Necessity of the transversality condition

In concave discounted infinite-horizon problems whose return rises with the current state and whose feasible set is star-shaped toward the origin, every interior optimal program with finite value satisfies the transversality condition: the discounted shadow value of the state vanishes.

**Setting.** Let $(X,\Gamma,u,\beta)$ be a reduced-form model with $X\subseteq\mathbb{R}^n_+$ and graph $\Omega$. Assume: (i) $\Omega$ is convex, and for every $(x,y)\in\Omega$ and $\lambda\in[0,1)$ both $(\lambda x,\lambda y)\in\Omega$ and $(x,\lambda y)\in\Omega$; (ii) $u$ is concave on $\Omega$, differentiable on the interior of $\Omega$, and nondecreasing in its first argument; (iii) $(x^*_t)$ is an optimal program from $x_0$ with $(x^*_t,x^*_{t+1})$ in the interior of $\Omega$ for every $t$, and $\sum_{t\ge0}\beta^tu(x^*_t,x^*_{t+1})$ is finite.

**Theorem (Kamihigashi 2001).** Under (i)-(iii),

$$
\lim_{t\to\infty}\beta^{t}D_1u(x^*_t,x^*_{t+1})\cdot x^*_t=0.
$$

**Remarks.** By (i) with $\lambda=0$, the pair $(0,0)$ lies in $\Omega$, so $u(0,0)$ is a finite real number. The Euler equation $D_2u(x^*_t,x^*_{t+1})+\beta D_1u(x^*_{t+1},x^*_{t+2})=0$ holds along an interior optimum, and $D_1u\ge0$ by monotonicity, so each term of the limit is nonnegative.

## Depends on

- [Reduced-form dynamic optimization model](reduced-form-dynamic-optimization-model.md)

## Proof depends on

- [Euler equation and transversality](../../recursive-dynamic-programming/euler-equation-and-transversality.md)

## Expansion

- For $\lambda\in(0,1)$ and a date $T$, compare the optimum with the feasible program that follows $x^*$ up to $x^*_T$ and then moves to $\lambda x^*_{T+1},\lambda x^*_{T+2},\dots$; optimality makes the tail loss nonnegative.
- Divide by $1-\lambda$ and let $\lambda\uparrow1$; concavity makes the difference quotients monotone, so the limit passes through the sum and the Euler equation turns the period-$T$ term into $-\beta^{T+1}D_1u_{T+1}\cdot x^*_{T+1}$.
- Concavity along the ray to the origin bounds each derivative term by $u(x^*_t,x^*_{t+1})-u(0,0)$, giving $0\le\beta^{T+1}D_1u_{T+1}\cdot x^*_{T+1}\le\sum_{t>T}\beta^t\big(u(x^*_t,x^*_{t+1})-u(0,0)\big)$.
- The right side is the tail of a convergent series, so it tends to zero as $T\to\infty$.

## Sources

- [Kamihigashi, Necessity of transversality conditions for infinite horizon problems, Econometrica 69 (2001)](https://doi.org/10.1111/1468-0262.00227)
