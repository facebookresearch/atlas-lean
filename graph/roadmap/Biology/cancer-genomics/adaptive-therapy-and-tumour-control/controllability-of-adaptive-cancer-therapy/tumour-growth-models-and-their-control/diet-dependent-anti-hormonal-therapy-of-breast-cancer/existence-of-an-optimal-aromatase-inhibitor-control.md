# Existence of an optimal aromatase-inhibitor control

An aromatase inhibitor of time-dependent strength lowers estrogen production in a model of ER-positive breast cancer with estrogen-sensitive and resistant cells. This page asks whether a treatment schedule minimizing tumor burden plus a quadratic treatment cost exists.

**Controlled model.** The [resistance-extended tumor–estrogen–fat model](well-posedness-of-the-resistance-extended-tumor-estrogen-fat-model.md), with sensitive cells $S$, resistant cells $R$, estrogen $E$ and fat $F$ and the same positive parameters, in which an aromatase inhibitor of strength $u(t)$ replaces the constant factor $p$ by $1-u$:

$$\frac{dS}{dt} = \frac{k_1E}{a_1+E}S\big(1 - m_1(S + \eta R)\big) - \frac{ca_2^l}{a_2^l + E^l}S - \frac{ca_3^l}{a_3^l + E^l}S,$$

$$\frac{dR}{dt} = k_3R\big(1 - m_1(S + \eta R)\big) + \frac{ca_3^l}{a_3^l + E^l}S, \qquad \frac{dE}{dt} = (1-u)rF - \mu E, \qquad \frac{dF}{dt} = k_2F(1 - m_2F) - \alpha(S+R)F.$$

**Optimal control problem.** For bounds $0 \le u_a \le u_b < 1$, minimize over measurable $u$ with $u_a \le u \le u_b$ on $[t_{tr},t_f]$

$$\mathcal{J}(u) = \int_{t_{tr}}^{t_f}\Big(\omega_SS + \omega_RR + \frac{\omega_u}{2}u^2\Big)\,dt,$$

with weights $\omega_S, \omega_R \ge 0$ and $\omega_u > 0$ (the source's Table 2 lists $\omega_S, \omega_R, \omega_u$ as "Positive weight coefficients"). The existence proof uses the convex quadratic term $\frac{\omega_u}{2}u^2$.

The source writes its control set as $u_a \le u \le u_b$ without a range; the range $0 \le u_a \le u_b < 1$ comes from its treatment parameter $p = 1 - u$, $0 < p \le 1$ (Section 3), and its computations use $u_a = 0$, $u_b = 0.99$. For $u > 1$ the estrogen equation can drive $E$ negative, where the Hill terms are undefined.

**Theorem 1 (existence).** For non-negative initial data $(S_0,R_0,E_0,F_0)$, an optimal control $u^*$ with corresponding state $(S^*,R^*,E^*,F^*)$ exists.

## Depends on

- [Well-posedness of the resistance-extended tumor–estrogen–fat model](well-posedness-of-the-resistance-extended-tumor-estrogen-fat-model.md)

## Proof depends on

- [Well-posedness of the resistance-extended tumor–estrogen–fat model](well-posedness-of-the-resistance-extended-tumor-estrogen-fat-model.md)

## Sources

- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler, Vessela N. Kristensen, Arnoldo Frigessi, Alvaro Köhn-Luque, "Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for Breast Cancer is Diet-Dependent", Bulletin of Mathematical Biology 86 (2024), 42, <https://doi.org/10.1007/s11538-023-01253-1>. Published version of arXiv:2301.10553, cited next; locators there refer to the arXiv version.
- Tuğba Akman, Lisa M. Arendt, Jürgen Geisler and Vessela N. Kristensen, *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer is diet-dependent*, arXiv:2301.10553 (2023), <https://doi.org/10.48550/arXiv.2301.10553>, Section 4: optimal control problem (4.1)–(4.2) and Theorem 1.
