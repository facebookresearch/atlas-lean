# Ramsey–Cass–Koopmans neoclassical optimal growth model

The discrete-time one-sector Ramsey–Cass–Koopmans optimal growth model chooses consumption and capital accumulation paths to maximize discounted lifetime utility subject to a neoclassical production technology.

A discrete-time **Ramsey–Cass–Koopmans economy** (with constant population normalized to $1$) consists of:

- a discount factor $\beta \in (0, 1)$ and a capital depreciation rate $\delta \in (0, 1]$;
- a neoclassical production function $f : [0, \infty) \to [0, \infty)$ that is continuous on $[0, \infty)$, twice continuously differentiable on $(0, \infty)$, satisfies $f(0) = 0$, $f'(k) > 0$, $f''(k) < 0$ for $k > 0$, and the Inada conditions $\lim_{k \downarrow 0} f'(k) = \infty$ and $\lim_{k \to \infty} f'(k) = 0$;
- a period utility function $u : (0, \infty) \to \mathbb{R}$ that is twice continuously differentiable with $u'(c) > 0$, $u''(c) < 0$, and $\lim_{c \downarrow 0} u'(c) = \infty$.

For every supplied $\beta$, $\delta$, $f$, and $u$ satisfying these conditions, the economy records exactly those parameters. Production and utility are represented by functions $f,u : \mathbb{R} \to \mathbb{R}$ extending their stated domains; no regularity, sign, or boundary conditions are imposed outside those domains.

Given initial capital $k_0 > 0$, a path $\{(c_t, k_{t+1})\}_{t=0}^{\infty}$, represented by $c,k : \mathbb{N} \to \mathbb{R}$, is interior feasible exactly when $k(0) = k_0$, $c_t > 0$, $k_{t+1} > 0$, and the aggregate resource constraint holds for every $t \in \mathbb{N}$:

$$
c_t + k_{t+1} = f(k_t) + (1 - \delta) k_t, \qquad t \ge 0.
$$

For any consumption sequence $c : \mathbb{N} \to \mathbb{R}$, the lifetime-utility relation assigns $v \in \mathbb{R} \cup \{-\infty,+\infty\}$ exactly when the chronological discounted partial sums converge to $v$ in the extended reals:

$$
\lim_{T \to \infty} \sum_{t=0}^{T-1} \beta^t u(c_t) = v.
$$

This convention permits infinite limits and imposes no finite-utility restriction. Paths without a convergent lifetime-utility value do not participate in the value comparison.

The social planner maximizes $\sum_{t=0}^{\infty} \beta^t u(c_t)$ over all interior feasible paths having such a value. A path is optimal exactly when it is interior feasible and has a lifetime-utility value $v$ such that every interior feasible path with a lifetime-utility value $w$ satisfies $w \le v$. This defines the planner's problem without asserting the existence of an optimal path.

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Chapter 2 (Section 2.1, pp. 9–13) and Section 5.1 (pp. 102–108).
- F. P. Ramsey, "A Mathematical Theory of Saving", *The Economic Journal* 38(152):543–559, 1928, [doi:10.2307/2224098](https://doi.org/10.2307/2224098), Section I (pp. 543–550, continuous-time origin).
- David Cass, "Optimum Growth in an Aggregative Model of Capital Accumulation", *The Review of Economic Studies* 32(3):233–240, 1965, [doi:10.2307/2295827](https://doi.org/10.2307/2295827), Section 1 (pp. 233–235, continuous-time formulation).
