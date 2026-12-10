# Stochastic growth model for GSSA

An agent chooses $\{k_{t+1}, c_t\}_{t\ge0}$ to maximize $\mathbb{E}_0\sum_{t\ge0}\beta^tu(c_t)$ subject to $c_t + k_{t+1} = (1-\delta)k_t + a_tf(k_t)$ and
$\ln a_{t+1} = \rho\ln a_t + \epsilon_{t+1}$, $\epsilon_{t+1} \sim N(0, \sigma^2)$, from a given $(k_0, a_0)$, with $\beta \in (0, 1)$, $\delta \in (0, 1]$,
$\rho \in (-1, 1)$, $\sigma \ge 0$, and $u, f$ strictly increasing, continuously differentiable and concave. The solution to this problem is represented by stochastic processes $\{c_t, k_{t+1}\}_{t\ge0}$ measurable with respect to $\{a_t\}_{t\ge0}$; at each time $t$ it satisfies
the Euler equation

$$u'(c_t) = \mathbb{E}_t\{\beta u'(c_{t+1})[1 - \delta + a_{t+1}f'(k_{t+1})]\} ,$$

and, in a recursive (Markov) equilibrium, decisions of period $t$ are functions of the current state $(k_t, a_t)$: a *recursive solution* consists of policy functions $k_{t+1} = K(k_t, a_t)$ and $c_t = C(k_t, a_t)$ satisfying the resource constraint, the productivity law and the Euler equation. The page assumes $k_0 > 0$ and $k_{t+1} > 0$ for all $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 2.1: equations (2)–(5).
