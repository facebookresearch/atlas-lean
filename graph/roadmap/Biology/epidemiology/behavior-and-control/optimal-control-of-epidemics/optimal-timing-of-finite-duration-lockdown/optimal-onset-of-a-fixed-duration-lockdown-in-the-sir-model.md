# Optimal onset of a fixed-duration lockdown in the SIR model

**Model.** Consider the [controlled SIR system](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/is-solution.md) for population fractions

$$\dot S = -u(t)\, \beta S I, \qquad \dot I = u(t)\, \beta S I - \gamma I, \qquad t \ge 0,$$

(in integral form), with $\gamma > 0$ and [$\mathcal{R}_0 = \beta/\gamma$](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/basic-reproduction-number.md) $> 1$, and the [herd-immunity threshold](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/herd-immunity-threshold.md) $S_{\mathrm{herd}} = 1/\mathcal{R}_0$. The initial state is $S(0) = S_0 > 0$, $I(0) = I_0 > 0$, $S_0 + I_0 \le 1$. The input $u(t)$ is the relative contact rate ($u = 1$: no restrictions; $u = 0$: complete lockdown), and $\alpha \in [0, 1)$ is the maximal lockdown intensity. Let $S_\infty(u) = \lim_{t \to \infty} S(t)$ ([limit of the susceptible fraction](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/is-final-susceptible.md)), so that the final size is $1 - S_\infty(u)$. For a duration $D > 0$ and an onset $T \ge 0$, let $\mathcal{U}_{\alpha, T, T+D}$ be the [measurable inputs](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/control-set.md) with $\alpha \le u \le 1$ on $[T, T + D]$ and $u = 1$ elsewhere, and let $u_{T, T+D}$ be the [maximal lockdown](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/lockdown-control.md), equal to $\alpha$ on $[T, T+D]$ and to $1$ elsewhere. With $(S_T, I_T)$ the solution under $u_{T, T+D}$ from $(S_0, I_0)$, define the [switching function](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/switching-function.md)

$$\psi(T) = 1 - \frac{I_T(T + D)}{I_T(T)} + (\alpha - 1)\, \gamma \int_T^{T + D} \frac{I_T(T + D)}{I_T(t)}\, dt .$$

**Theorem.** Let $\alpha \in [0, 1)$ and $D > 0$.

1. The [problem](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/is-optimal-final-susceptible.md)

    $$\max_{T \ge 0}\ \max_{u \in \mathcal{U}_{\alpha, T, T + D}} S_\infty(u)$$

    (minimize the final size using at most $D$ time units of distancing, starting at any time) is solved by a [bang-bang input](../../../sir-seir-and-sis-models/sir-model-with-a-fixed-duration-lockdown/is-optimal-lockdown-start.md) $u_{T^*, T^* + D}$ with $T^* \ge 0$, and by no other input: every $u \in \mathcal{U}_{\alpha, T, T+D}$, $T \ge 0$, with $S_\infty(u)$ equal to the optimal value equals $u_{T^*, T^* + D}$ almost everywhere on $[0, \infty)$.
2. If $\alpha > 0$: $T^* = 0$ when $\psi(0) \ge 0$; when $\psi(0) < 0$, $T^*$ is the unique root of $\psi$, with $\psi < 0$ on $[0, T^*)$ and $\psi > 0$ on $(T^*, \infty)$. If $T^* > 0$, then $S(T^*) > S_{\mathrm{herd}}$: partial lockdown starts before the epidemic peak.
3. If $\alpha = 0$: $T^* = 0$ when $S_0 \le S_{\mathrm{herd}}$, and $S(T^*) = S_{\mathrm{herd}}$ when $S_0 > S_{\mathrm{herd}}$: complete lockdown starts exactly at the epidemic peak. In both cases a lockdown never starts after herd immunity is reached.
4. For fixed $S_0 \in (S_{\mathrm{herd}}, 1)$, $T^* \to \infty$ as $I_0 \to 0^+$: for every $M$, every optimal onset is at least $M$ once $I_0 > 0$ is small enough.
5. (Monotonicity) The optimal value $S^*_\infty(\alpha, D)$ is strictly increasing in $D$ and strictly decreasing in $\alpha$: if $0 \le \alpha' \le \alpha < 1$, $0 < D \le D'$ and $(\alpha', D') \ne (\alpha, D)$, then $S^*_\infty(\alpha, D) < S^*_\infty(\alpha', D')$.

## Sources

- P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic final size?", Journal of Theoretical Biology 511 (2021), 110557, Section 2, Eqs. (1)–(6), Theorems 1 and 2, <https://doi.org/10.1016/j.jtbi.2020.110557> (PMCID: PMC7833531); preprint arXiv:2009.14648 (2020), Theorem 1 (items 1, 2 and 4), Section 4.4, Step 4 (item 3) and Theorem 2 (item 5).
