# GSSA iteration

For the [stochastic growth model](stochastic-growth-model-for-gssa.md), fix a parametric family $\Psi(k, a; b)$ for the capital policy,
a simulation length $T$, an initial state $(k_0, a_0)$, a draw $\epsilon_1, \dots, \epsilon_T$ with the implied productivity path $a_t$,
integration nodes and weights $\{\epsilon_{t+1,j}, \omega_{t,j}\}_{j=1}^J$, a regression norm, a damping parameter $\xi \in (0, 1]$ and a
tolerance $\varpi > 0$. Starting from $b^{(1)}$, iteration $p$ of the *generalized stochastic simulation algorithm* is:

1. simulate $k_{t+1} = \Psi(k_t, a_t; b^{(p)})$ and $c_t = (1-\delta)k_t + a_tf(k_t) - k_{t+1}$ for $t = 0, \dots, T$;
2. for each $t \le T - 1$ form the quadrature approximation of the conditional expectation in the
   [fixed-point form of the Euler equation](euler-equation-as-a-fixed-point-condition.md),

    $$y_t = \sum_{j=1}^J\omega_{t,j}\,\beta\frac{u'(c_{t+1,j})}{u'(c_t)}\bigl[1 - \delta + a_{t+1,j}f'(k_{t+1})\bigr]k_{t+1} ,$$

    where
   $a_{t+1,j} = a_t^\rho e^{\epsilon_{t+1,j}}$, $k_{t+2,j} = \Psi(k_{t+1}, a_{t+1,j}; b^{(p)})$ and $c_{t+1,j} = (1-\delta)k_{t+1} + a_{t+1,j}f(k_{t+1}) - k_{t+2,j}$;

3. let $\hat b$ minimize the chosen norm of the residuals $\varepsilon_t$ in $y_t = \Psi(k_t, a_t; b) + \varepsilon_t$;
4. stop if

    $$\frac1T\sum_{t=1}^T\bigl|(k^{(p)}_{t+1} - k^{(p-1)}_{t+1})/k^{(p)}_{t+1}\bigr| < \varpi ;$$

5. otherwise set $b^{(p+1)} = (1 - \xi)b^{(p)} + \xi\hat b$ and repeat.

The candidate is then tested on a separate set of points $(k_\tau, a_\tau)$ by the unit-free Euler residuals

$$\mathcal E(k_\tau, a_\tau) = \mathbb{E}_\tau\bigl\{\beta\frac{u'(c_{\tau+1})}{u'(c_\tau)}[1 - \delta + a_{\tau+1}f'(k_{\tau+1})]\bigr\} - 1 ,$$

computed with
an accurate integration rule.

## Depends on

- [Stochastic growth model for GSSA](stochastic-growth-model-for-gssa.md)
- [Euler equation as a fixed-point condition](euler-equation-as-a-fixed-point-condition.md)

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 2.2: Stage 1 (Steps 1–5, equations (8)–(11)) and Stage 2 (equation (12)).
