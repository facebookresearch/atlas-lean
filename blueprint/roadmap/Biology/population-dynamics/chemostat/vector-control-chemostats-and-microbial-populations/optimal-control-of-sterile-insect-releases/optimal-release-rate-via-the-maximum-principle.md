# Optimal release rate via the maximum principle

For the free-terminal-time optimal control problem of sterile-male releases, this page describes what the Pontryagin maximum principle says about an optimal release rate and an optimal campaign length, in terms of the Hamiltonian of the problem and its adjoint variables.

**Model.** Let $M$ and $F$ be wild males and fertilized wild females, and $M_S$ released sterile males, released at rate $u(t) \ge 0$:

$$
\begin{aligned}
\dot M &= r\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_M M,\\
\dot F &= (1 - r)\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_F F,\\
\dot M_S &= u(t) - \mu_S M_S ,
\end{aligned}
$$

with sex ratio $r \in (0,1)$, fecundity $\rho$, mating competitiveness $\gamma > 0$ of sterile males (a female mates with a wild male with probability $M/(M + \gamma M_S)$), density-dependent larval survival $e^{-\beta(M+F)}$ and mortalities $\mu_M, \mu_F, \mu_S$.

**Problem.** Release rates are bounded measurable functions $u$ with values in $[0, u_{\max}]$, where $u_{\max} > 0$ is the maximal release capacity, and the state starts from $M(0) > 0$, $F(0) > 0$, $M_S(0) \ge 0$. For weights $A_1, A_2, A_3 \ge 0$, $A_4 > 0$ and a small target $\varepsilon > 0$, consider the free-terminal-time problem

$$
\min_{0 \le u(t) \le u_{\max},\ 0 < T < \infty} \mathcal{J}(u, T) = A_1\big(F(T) - \varepsilon\big)^2 + \int_0^T \Big(A_2 F(t) + A_3 + \tfrac12 A_4 u(t)^2\Big)\,\mathrm{d}t
$$

subject to the model, where $F(t)$ is the female component of the solution driven by $u$. A solution of the problem is a pair $(u^*, T^*)$, with $0 < T^* < \infty$ and $u^*$ a release rate on $[0, T^*]$, such that $\mathcal{J}(u^*, T^*) \le \mathcal{J}(u, T)$ for all release rates $u$ and times $T$.

**Hamiltonian and adjoint.** Write $\mathbf{X} = (M, F, M_S)$, and let $f_M(\mathbf{X})$ and $f_F(\mathbf{X})$ be the right-hand sides of the equations for $\dot M$ and $\dot F$. The Hamiltonian of the problem, in the maximization convention, is

$$
H(\mathbf{X}, u, \boldsymbol{\lambda}) = -A_2 F - A_3 - \tfrac12 A_4 u^2 + \lambda_1 f_M(\mathbf{X}) + \lambda_2 f_F(\mathbf{X}) + \lambda_3\,(u - \mu_S M_S),
$$

with $\boldsymbol{\lambda} = (\lambda_1, \lambda_2, \lambda_3)$, and the maximized Hamiltonian is $\mathcal{H}(\mathbf{X}, \boldsymbol{\lambda}) = \max_{0 \le v \le u_{\max}} H(\mathbf{X}, v, \boldsymbol{\lambda})$. For a pair $(u^*, T^*)$ with state $\mathbf{X}^* = (M^*, F^*, M_S^*)$, an adjoint function is a piecewise differentiable $\boldsymbol{\lambda} : [0, T^*] \to \mathbb{R}^3$ with

$$
\dot{\boldsymbol{\lambda}} = -H_{\mathbf{X}}(\mathbf{X}^*, u^*, \boldsymbol{\lambda}), \qquad \lambda_1(T^*) = 0, \quad \lambda_2(T^*) = -2A_1\big(F^*(T^*) - \varepsilon\big), \quad \lambda_3(T^*) = 0;
$$

$\lambda_1$, $\lambda_2$ and $\lambda_3$ are the adjoint variables of $M$, $F$ and $M_S$.

**Theorem.** Assume $A_4 > 0$, and let $(u^*, T^*)$ be a solution of the problem, with state $\mathbf{X}^*$. By the maximum principle for free terminal time, the optimal control is the projection

$$
u^*(t) = \max\Big\{0, \min\Big\{\frac{\lambda_3(t)}{A_4},\ u_{\max}\Big\}\Big\} \quad \text{for almost every } t \in [0, T^*],
$$

where $\lambda_3$ is the adjoint variable of $M_S$ for some adjoint function $\boldsymbol{\lambda}$ of $(u^*, T^*)$, and the maximized Hamiltonian vanishes at $T^*$: $\mathcal{H}\big(\mathbf{X}^*(T^*), \boldsymbol{\lambda}(T^*)\big) = 0$.

## Expansion

The quadratic cost makes $H_{uu} = -A_4 < 0$, which gives the projected formula for $u^*$. The $A_3$ term penalizes campaign duration, pushing towards releases near $u_{\max}$ early, which motivates periodic impulsive release schedules that approximate the continuous program.

## Sources

- Pierre-Alexandre Bliman, Daiver Cardona-Salgado, Yves Dumont and Olga Vasilieva, "Optimal Control Approach for Implementation of Sterile Insect Techniques", arXiv (2019), Section 3 (maximum principle for free terminal time and the optimal control formula), <https://doi.org/10.48550/arXiv.1911.00034>.
