# Optimality system for aromatase-inhibitor control

An aromatase inhibitor of time-dependent strength lowers estrogen production in a model of ER-positive breast cancer with estrogen-sensitive and resistant cells. This page asks what adjoint system and control formula an optimal treatment schedule satisfies.

**Optimal control problem.** The controlled model and cost functional of [the existence theorem](existence-of-an-optimal-aromatase-inhibitor-control.md): state $(S,R,E,F)$ of sensitive cells, resistant cells, estrogen and fat, with estrogen equation $\frac{dE}{dt} = (1-u)rF - \mu E$, control bounds $0 \le u_a \le u \le u_b < 1$ on $[t_{tr},t_f]$, and cost

$$\mathcal{J}(u) = \int_{t_{tr}}^{t_f}\Big(\omega_SS + \omega_RR + \frac{\omega_u}{2}u^2\Big)\,dt,$$

with weights $\omega_S, \omega_R \ge 0$ and $\omega_u > 0$. For $\omega_u < 0$ the Hamiltonian is concave in $u$, so the projection formula below fails.

**Theorem 2 (optimality system).** Let $u^*$ be an optimal control with state $(S^*,R^*,E^*,F^*)$. There are adjoint variables $\lambda_1,\dots,\lambda_4$ with $\lambda_i' = -\partial\mathcal{H}/\partial x_i$ for the Hamiltonian $\mathcal{H} = \omega_SS + \omega_RR + \tfrac{\omega_u}{2}u^2 + \lambda\cdot(\text{right-hand side})$ and transversality $\lambda_i(t_f) = 0$; in particular $\lambda_3' = \dots + \mu\lambda_3$ and $\lambda_4' = -\lambda_3(1-u^*)r - \lambda_4\big(k_2 - 2k_2m_2F - \alpha(S+R)\big)$. The optimal control is the projection

$$u^* = \min\Big(u_b,\ \max\Big(u_a,\ \frac{rF\lambda_3}{\omega_u}\Big)\Big).$$

## Depends on

- [Existence of an optimal aromatase-inhibitor control](existence-of-an-optimal-aromatase-inhibitor-control.md)

## Proof depends on

None.

## Sources

- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler, Vessela N. Kristensen, Arnoldo Frigessi, Alvaro Köhn-Luque, "Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer is Diet-Dependent", Bulletin of Mathematical Biology 86 (2024), 42, <https://doi.org/10.1007/s11538-023-01253-1>. Published version of arXiv:2301.10553, cited next; locators there refer to the arXiv version.
- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler and Vessela N. Kristensen, *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer is diet-dependent*, arXiv:2301.10553 (2023), <https://doi.org/10.48550/arXiv.2301.10553>, Section 4: Theorem 2 (adjoint system (4.3) and control formula (4.4)).
