# Stochastic one-sector growth model

In the stochastic one-sector growth model, output at date $t$ is $x_t$. A planner splits it into consumption $c_t \ge 0$ and capital $k_t \ge 0$ with $c_t + k_t = x_t$, and next period's output is $x_{t+1} = f(k_t, r_t)$, where the shocks $r_t$ are independent and identically distributed, with a common distribution on a compact interval $[a, b] \subset (0, \infty)$ whose support has smallest point $a$ and largest point $b$, and $r_t$ is realized after $k_t$ is chosen. The planner maximizes

$$
\mathbb{E}\left[\sum_{t=0}^{\infty} \beta^t u(c_t)\right], \quad 0 < \beta < 1,
$$

over policies under which $c_t$ depends only on the initial output $x_0 > 0$ and the shocks up to date $t - 1$.

- **Utility.** The utility $u$ is bounded and continuous on $[0, \infty)$, continuously differentiable, strictly increasing and strictly concave on $(0, \infty)$, with $u'(c) \to \infty$ as $c \to 0$.
- **Technology.** The technology $f : [0, \infty) \times [a, b] \to [0, \infty)$ is jointly continuous, $f(k, \cdot)$ is nondecreasing for each $k$, and for every $r \in [a, b]$ the function $f(\cdot, r)$ is continuously differentiable, strictly increasing and strictly concave on $(0, \infty)$, with $f(0, r) = 0$ and the Inada conditions $f_k(k, r) \to \infty$ as $k \to 0$ and $f_k(k, r) \to 0$ as $k \to \infty$.

## Sources

- William A. Brock and Leonard J. Mirman, "Optimal economic growth and uncertainty: The discounted case", *Journal of Economic Theory* 4(3):479–513, 1972, [doi:10.1016/0022-0531(72)90135-4](https://doi.org/10.1016/0022-0531(72)90135-4); Section 1 for the model.
- Nancy L. Stokey, Robert E. Lucas, Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76).
