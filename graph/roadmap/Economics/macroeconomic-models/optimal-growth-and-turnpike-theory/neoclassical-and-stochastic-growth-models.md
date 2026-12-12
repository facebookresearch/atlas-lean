# Neoclassical and Stochastic Growth Models

This page fixes the growth models used by the theorems in this folder: the one-sector neoclassical model in discrete time, aggregate production with technical change, the von Neumann model of multisector production, and the one-sector model with random production.

## One-sector neoclassical model

Output per worker, net of population growth and together with undepreciated capital, is a function $f : [0, \infty) \to [0, \infty)$ that is twice continuously differentiable, with $f(0) = 0$, $f' > 0$ and $f'' < 0$ on $(0, \infty)$. A *feasible path* from $k_0 > 0$ is a sequence $(k_t, c_t)_{t \ge 0}$ with $k_t \ge 0$, $c_t \ge 0$ and

$$
k_{t+1} = f(k_t) - c_t \quad \text{for every } t \ge 0.
$$

A feasible path is *inefficient* if another feasible path from the same $k_0$ has $c_t' \ge c_t$ for every $t$, with strict inequality for some $t$, and *efficient* otherwise. The *golden-rule* capital stock $k_{\mathrm{g}}$ solves $f'(k_{\mathrm{g}}) = 1$ when such a point exists.

## Production with technical change

Aggregate output is $Y = F(K, L, t)$, where $F$ is positive, continuously differentiable, homogeneous of degree one in capital $K$ and labor $L$ for each date $t$, and strictly concave in $K$. Technical change is *Harrod neutral* if, at every constant capital–output ratio $K / Y = v$, the marginal product of capital $F_K$, equivalently the relative share of capital $F_K K / Y$, does not change with $t$. It is *labor augmenting* if there are a function $G$, homogeneous of degree one, and a positive function $A$ with

$$
F(K, L, t) = G\big(K, A(t) L\big).
$$

In the *growth model with constant saving*, labor grows as $L(t) = L(0) e^{n t}$ and capital accumulates as $\dot K = s F(K, L, t)$ with saving rate $s \in (0, 1)$.

## Von Neumann model

A *technology* is a closed convex cone $T \subseteq \mathbb{R}^m_+ \times \mathbb{R}^m_+$ of input–output pairs $(x, y)$ such that $(0, y) \in T$ implies $y = 0$. A *program* of length $N$ from initial stocks $x_0$ is a sequence $x_0, x_1, \dots, x_N$ with $(x_{t-1}, x_t) \in T$ for every $t$. A *von Neumann ray* is a triple $(\bar x, \lambda, \bar p)$ of stocks $\bar x \ge 0$ with $\bar x \ne 0$, a growth factor $\lambda > 0$ with $(\bar x, \lambda \bar x) \in T$, and a price vector $\bar p \ge 0$ such that

$$
\bar p \cdot y \le \lambda \, \bar p \cdot x \quad \text{for every } (x, y) \in T, \qquad \bar p \cdot \bar x > 0 .
$$

The ray is *strict* if the inequality is strict for every $(x, y) \in T$ that is not a multiple of $(\bar x, \lambda \bar x)$. The *von Neumann facet* of the ray is the set of processes that break even at the ray's prices and growth factor,

$$
F = \lbrace (x, y) \in T : \bar p \cdot y = \lambda \, \bar p \cdot x \rbrace ,
$$

so the ray is strict exactly when $F$ consists of the nonnegative multiples of $(\bar x, \lambda \bar x)$. For nonzero vectors, the *angular distance* to the ray is $d(x, \bar x) = \lVert x / \lVert x \rVert - \bar x / \lVert \bar x \rVert \rVert$.

## Stochastic one-sector model

Output at date $t$ is $x_t$. A planner splits it into consumption $c_t \ge 0$ and capital $k_t \ge 0$ with $c_t + k_t = x_t$, and next period's output is $x_{t+1} = f(k_t, r_t)$, where the shocks $r_t$ are independent and identically distributed, with a common distribution on a compact interval $[a, b] \subset (0, \infty)$ whose support has smallest point $a$ and largest point $b$, and $r_t$ is realized after $k_t$ is chosen. The planner maximizes

$$
\mathbb{E}\left[\sum_{t=0}^{\infty} \beta^t u(c_t)\right], \quad 0 < \beta < 1,
$$

over policies under which $c_t$ depends only on the history of shocks up to date $t - 1$ and the initial output $x_0 > 0$. The utility $u$ is bounded and continuous on $[0, \infty)$, continuously differentiable, strictly increasing and strictly concave on $(0, \infty)$, with $u'(c) \to \infty$ as $c \to 0$. The technology $f : [0, \infty) \times [a, b] \to [0, \infty)$ is jointly continuous, $f(k, \cdot)$ is nondecreasing for each $k$, and for every $r \in [a, b]$ the function $f(\cdot, r)$ is continuously differentiable, strictly increasing and strictly concave, with $f(0, r) = 0$ and the Inada conditions $f_k(k, r) \to \infty$ as $k \to 0$ and $f_k(k, r) \to 0$ as $k \to \infty$.

## Depends on

- [Solow Law](../solow-growth-model/solow-law.md)
- [Ramsey–Cass–Koopmans Economy](../dynamic-and-stochastic-macroeconomics/ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md)

## Sources

- David Cass, "On capital overaccumulation in the aggregative, neoclassical model of economic growth: A complete characterization", *Journal of Economic Theory* 4(2):200–223, 1972, [doi:10.1016/0022-0531(72)90149-4](https://doi.org/10.1016/0022-0531(72)90149-4).
- Hirofumi Uzawa, "Neutral Inventions and the Stability of Growth Equilibrium", *The Review of Economic Studies* 28(2):117–124, 1961, [doi:10.2307/2295709](https://doi.org/10.2307/2295709).
- Roy Radner, "Paths of Economic Growth that are Optimal with Regard only to Final States: A Turnpike Theorem", *The Review of Economic Studies* 28(2):98–104, 1961, [doi:10.2307/2295707](https://doi.org/10.2307/2295707).
- William A. Brock and Leonard J. Mirman, "Optimal economic growth and uncertainty: The discounted case", *Journal of Economic Theory* 4(3):479–513, 1972, [doi:10.1016/0022-0531(72)90135-4](https://doi.org/10.1016/0022-0531(72)90135-4).
- Nancy L. Stokey, Robert E. Lucas, Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76).
