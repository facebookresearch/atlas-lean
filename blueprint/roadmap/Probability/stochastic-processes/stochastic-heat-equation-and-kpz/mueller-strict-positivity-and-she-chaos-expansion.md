# Wiener chaos expansion and Mueller strict positivity for the multiplicative SHE

The multiplicative 1D stochastic heat equation $\partial_t Z = \frac{1}{2}\partial_{xx} Z + Z\xi$ admits an $L^2$-convergent Wiener chaos series and satisfies Mueller's theorem: nonnegative nontrivial initial data yield $Z(t, x) > 0$ for all $t > 0, x \in \mathbb{R}$ a.s.

Consider the linear multiplicative 1D stochastic heat equation $\partial_t Z = \frac{1}{2}\partial_{xx} Z + Z\xi$ with nonnegative nontrivial initial data $Z_0 \ge 0$, either a continuous function with at most exponential growth $\sup_x e^{-a|x|} Z_0(x) < \infty$ ($a > 0$) or narrow-wedge measure data $Z_0 = \delta_0$. By the weighted-norm Walsh mild existence theorem (requiring $\sup_{t \le T, x} e^{-a|x|} \sqrt{t}\, \|Z(t, x)\|_{L^2} < \infty$ for every $T > 0$; Bertini–Cancrini / Khoshnevisan), there is a unique mild solution $Z(t, x)$ satisfying:

1. **Wiener chaos expansion:** for every $t > 0$ and $x \in \mathbb{R}$, $Z(t, x)$ equals the $L^2$-convergent iterated Walsh-integral series

    $$
    Z(t, x) = (p_t * Z_0)(x) + \sum_{k=1}^{\infty} \int_{0 < s_1 < \dots < s_k < t} \int_{\mathbb{R}^k} p_{t-s_k}(x - y_k) \cdots p_{s_2-s_1}(y_2 - y_1) (p_{s_1} * Z_0)(y_1)\, \xi(ds_1, dy_1) \cdots \xi(ds_k, dy_k).
    $$

2. **Mueller's strict positivity theorem:** almost surely, $Z(t, x) > 0$ simultaneously for all $t > 0$ and all $x \in \mathbb{R}$.

## Depends on

- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](stochastic-heat-equation-walsh-mild-solution.md)

## Proof depends on

- [Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation](stochastic-heat-equation-walsh-mild-solution.md)

## Sources

- C. Mueller, *On the support of solutions to the heat equation with noise*, Stochastics Stochastics Rep. 37 (1991), 225–245, Theorem 1 (function initial data), [DOI](https://doi.org/10.1080/17442509108833738).
- G. R. Moreno Flores, *On the (strict) positivity of solutions of the stochastic heat equation*, Ann. Probab. 42 (2014), 1635–1643, Theorem 1 (narrow-wedge $\delta_0$ data), [Project Euclid](https://doi.org/10.1214/14-AOP911).
- L. Bertini and N. Cancrini, *The stochastic heat equation: Feynman–Kac formula and intermittence*, J. Statist. Phys. 78 (1995), 1377–1401, [Springer](https://doi.org/10.1007/BF02180136).
- D. Khoshnevisan, *Analysis of Stochastic Partial Differential Equations*, CBMS Regional Conference Series in Mathematics 119, American Mathematical Society (2014), [AMS](https://doi.org/10.1090/cbms/119), Chapter 7.
