# Garnier's theorem on accelerating solutions of integro-differential KPP equations with fat-tailed dispersal kernels

For KPP equations with nonlocal dispersal by a kernel lighter than no exponential, level sets of solutions accelerate: they move superlinearly in time, so no traveling waves describe the invasion.

Let $J \ge 0$ be even and continuous with $\int_{\mathbb{R}} J = 1$, decreasing on $[x_0, \infty)$ for some $x_0$, and fat-tailed: $J(x)e^{\eta x} \to \infty$ as $x \to \infty$ for every $\eta > 0$. Let $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$, $f > 0$ on $(0, 1)$ and $0 < f(u) \le f'(0)u$ for $0 < u < 1$. Consider $u_t = J * u - u + f(u)$ on $\mathbb{R}$ with $0 \le u_0 \le 1$ compactly supported and $u_0 \not\equiv 0$, and for $\lambda \in (0, 1)$ let $x_\lambda(t) = \sup\{x : u(t, x) \ge \lambda\}$.

**Theorem (Garnier 2011).** Under the hypotheses above, for every $\lambda \in (0, 1)$

$$
\lim_{t \to \infty} \frac{x_\lambda(t)}{t} = \infty ,
$$

with explicit upper and lower bounds on $x_\lambda(t)$ in terms of the inverse of the tail of $J$; for instance, kernels decaying like $\lvert x\rvert^{-\alpha}$ give level sets moving exponentially fast in time.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonlocal dispersal KPP equation and nonexistence of traveling waves for fat tails
2. Sub-solutions exploiting heavy tails and the lower bound on level sets
3. Super-solutions from the linearized equation and the upper bound

## Sources

- [J. Garnier, *Accelerating Solutions in Integro-Differential Equations*, SIAM J. Math. Anal. 43 (2011), 1955-1974](https://doi.org/10.1137/10080693X)
