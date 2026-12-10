# Monotonicity of the optimal SIR lockdown value

This page is about an SIR epidemic under a lockdown of bounded intensity and fixed duration, with a start time that is free to choose. It asks how the best achievable final proportion of susceptibles depends on the allowed duration and on the maximal lockdown intensity.

**Setting.** Consider the controlled SIR system

$$\dot S = -u(t) \beta S I, \qquad \dot I = u(t) \beta S I - \gamma I,$$

with $S(0) = S_0 > 0$, $I(0) = I_0 > 0$, $S_0 + I_0 \le 1$ and basic reproduction number $\mathcal{R}_0 = \beta/\gamma > 1$. The control $u$ models social distancing. For a maximal lockdown intensity $\alpha \in [0,1)$ and a window $[T, T']$, let $\mathcal{U}_{\alpha, T, T'}$ be the controls with $\alpha \le u \le 1$ on $[T, T']$ and $u = 1$ elsewhere. Write $S_\infty(u) = \lim_{t\to\infty} S(t)$, so the final size is $1 - S_\infty(u)$. For a duration $D > 0$, the optimal value is

$$S^*_\infty = \sup_{T \ge 0} \sup_{u \in \mathcal{U}_{\alpha, T, T+D}} S_\infty(u),$$

which, for a fixed initial state $(S_0, I_0)$, is a function of $D$ and $\alpha$.

**Theorem.** For a fixed initial state $(S_0, I_0)$ with $S_0 > 0$ and $I_0 > 0$, the optimal value $S^*_\infty$ is strictly increasing in $D$ and strictly decreasing in $\alpha$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Optimal timing of a fixed-duration SIR lockdown](optimal-timing-of-a-fixed-duration-sir-lockdown.md)

## Expansion

Uniqueness of the optimal control gives the strict monotonicity in $D$ and $\alpha$.

## Sources

- Pierre-Alexandre Bliman, Michel Duprez, "How Best Can Finite-Time Social Distancing Reduce Epidemic Final Size?", arXiv (2020). Theorem 2. <https://doi.org/10.48550/arXiv.2009.14648> Published version: Journal of Theoretical Biology 511 (2021) 110557, <https://doi.org/10.1016/j.jtbi.2020.110557>.
