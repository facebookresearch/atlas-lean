# Ramsey–Cass–Koopmans neoclassical optimal growth model

The discrete-time one-sector Ramsey–Cass–Koopmans optimal growth model chooses consumption and capital accumulation paths to maximize discounted lifetime utility subject to a neoclassical production technology.

A discrete-time **Ramsey–Cass–Koopmans economy** (with constant population normalized to $1$) consists of:

- a discount factor $\beta \in (0, 1)$ and a capital depreciation rate $\delta \in (0, 1]$;
- a neoclassical production function $f : [0, \infty) \to [0, \infty)$ that is continuous on $[0, \infty)$, twice continuously differentiable on $(0, \infty)$, satisfies $f(0) = 0$, $f'(k) > 0$, $f''(k) < 0$ for $k > 0$, and the Inada conditions $\lim_{k \downarrow 0} f'(k) = \infty$ and $\lim_{k \to \infty} f'(k) = 0$;
- a period utility function $u : (0, \infty) \to \mathbb{R}$ that is twice continuously differentiable with $u'(c) > 0$, $u''(c) < 0$, and $\lim_{c \downarrow 0} u'(c) = \infty$.

Given initial capital $k_0 > 0$, an interior feasible path $\{(c_t, k_{t+1})\}_{t=0}^{\infty}$ satisfies $c_t > 0$, $k_{t+1} > 0$, and the aggregate resource constraint

$$
c_t + k_{t+1} = f(k_t) + (1 - \delta) k_t, \qquad t \ge 0.
$$

The social planner maximizes $\sum_{t=0}^{\infty} \beta^t u(c_t)$ over all interior feasible paths.

## Depends on

None.

## Proof depends on

None.

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Chapter 2 (Section 2.1, pp. 9–13) and Section 5.1 (pp. 102–108).
- F. P. Ramsey, "A Mathematical Theory of Saving", *The Economic Journal* 38(152):543–559, 1928, [doi:10.2307/2224098](https://doi.org/10.2307/2224098), Section I (pp. 543–550, continuous-time origin).
- David Cass, "Optimum Growth in an Aggregative Model of Capital Accumulation", *The Review of Economic Studies* 32(3):233–240, 1965, [doi:10.2307/2295827](https://doi.org/10.2307/2295827), Section 1 (pp. 233–235, continuous-time formulation).
