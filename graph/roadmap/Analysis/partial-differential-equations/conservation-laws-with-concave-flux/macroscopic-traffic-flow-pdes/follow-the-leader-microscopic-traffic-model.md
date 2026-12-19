# Follow-the-Leader microscopic traffic ODE model

The Follow-the-Leader (FTL) model moves $N + 1$ ordered vehicles on the line: each follower moves with a decreasing velocity map evaluated at the discrete density, the vehicle mass $\ell$ divided by the headway to the vehicle ahead, and the leader moves at the maximal speed.

Let $N \ge 1$, let $\ell > 0$ (the mass of each vehicle), and let $v \in C^1([0, \infty))$ be strictly decreasing with $v(0) = v_{\max} \in \mathbb{R}$. Given initial positions $\bar{x}_0 < \bar{x}_1 < \dots < \bar{x}_N$, the **Follow-the-Leader system** is

$$
\dot{x}_N(t) = v_{\max}, \qquad \dot{x}_i(t) = v\!\left(\frac{\ell}{x_{i+1}(t) - x_i(t)}\right) \quad (0 \le i \le N - 1), \qquad x_i(0) = \bar{x}_i \quad (0 \le i \le N).
$$

The maximal initial discrete density is $R = \max_{0 \le i \le N - 1} \ell / (\bar{x}_{i+1} - \bar{x}_i)$, so that $\bar{x}_{i+1} - \bar{x}_i \ge \ell / R$ for every $i$. Along a solution with $x_0(t) < \dots < x_N(t)$, the **discrete densities** are $y_i(t) = \ell / (x_{i+1}(t) - x_i(t))$ for $0 \le i \le N - 1$, the piecewise-constant **discretised density** is

$$
\hat{\rho}(t, x) = \sum_{i=0}^{N-1} y_i(t)\, \mathbf{1}_{[x_i(t),\, x_{i+1}(t))}(x),
$$

and the **empirical measure** is $\tilde{\rho}(t) = \ell \sum_{i=0}^{N-1} \delta_{x_i(t)}$.

## Sources

- [M. Di Francesco and M. D. Rosini, Rigorous derivation of nonlinear scalar conservation laws from follow-the-leader type models via many particle limit, *Arch. Ration. Mech. Anal.* 217 (2015), 831–871](https://doi.org/10.1007/s00205-015-0843-4), Section 2.2, eqs. (2.6)–(2.7), and Section 2.4, conditions (V1)–(V2) and eqs. (2.17), (2.19), (2.20) (numbering of arXiv:1404.7062v2).
