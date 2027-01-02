# Threshold for endemic equilibria of an SVQI model with memory-driven isolation and vaccination

Susceptibles $S$, vaccinated $V$, voluntarily isolated (quarantined) $Q$ and infectives $I$ react to the recent history of infection through the weighted memory

$$(f * I)(t) = \int_0^\tau f(s)\,I(t-s)\,ds, \qquad f \ge 0, \quad \int_0^\tau f = 1,$$

which drives isolation at rate $g_1(f*I) = q_1 (f*I)$, vaccination at rate $g_2(f*I) = q_2(f*I)$, and return from isolation at the decreasing rate $h(f*I) = \delta/(1 + \alpha (f*I))$:

$$S' = b - \beta SI - g_1(f*I)S - g_2(f*I)S - \mu S + h(f*I)Q + \rho V,$$

$$V' = g_2(f*I)S + \lambda Q - (\rho + \mu)V, \qquad Q' = g_1(f*I)S - h(f*I)Q - \sigma\beta QI - (\lambda + \mu)Q,$$

$$I' = \beta SI + \sigma\beta QI - (\gamma + \mu)I,$$

with recruitment $b$, transmission $\beta$, natural death $\mu$, recovery $\gamma$, waning of vaccine protection $\rho$, transfer from isolation to vaccination $\lambda$, imperfect isolation $\sigma$, isolation and vaccination sensitivities $q_1, q_2$, maximal return rate $\delta$ and its damping $\alpha$. Assume $b, \beta, \mu, \gamma, \rho, \lambda, q_1, q_2, \delta, \alpha > 0$ and $0 \le \sigma < 1$. The basic reproduction number is

$$R_0 = \frac{b\beta}{\mu(\gamma + \mu)}.$$

An equilibrium is a constant state $(S, V, Q, I) \in \mathbb R^4$ at which the four right-hand sides vanish, the memory then being $(f*I) = I$; it is endemic if $I > 0$.

**Theorem.** An endemic equilibrium exists if and only if $R_0 > 1$.

## Remarks

The source's claims beyond the statement above. Other pages state related results, some in a weaker form or under further hypotheses given there:

- Solutions: [Existence and uniqueness of solutions of the memory-driven SVQI model](exists-unique-is-solution.md), [Nonnegativity of solutions](nonneg.md), [Boundedness of the total population](total-le-max.md) and [Positive invariance of `Γ`](maps-to-feasible-region.md).
- The disease-free equilibrium $E^0 = (b/\mu, 0, 0, 0)$: [The disease-free state is an equilibrium](is-equilibrium-dfe.md) and [Uniqueness of the disease-free equilibrium](eq-dfe-of-is-equilibrium.md); for $R_0 \le 1$, [Lyapunov stability of the disease-free state](is-lyapunov-stable-dfe.md), [Global attractivity of the disease-free state](tendsto-dfe.md) and [Local asymptotic stability of the disease-free state](is-locally-asymptotically-stable-dfe.md); for $R_0 > 1$, [Solutions leave a neighborhood of the disease-free state](exists-escape-of-one-lt.md) and [Instability of the disease-free state](not-is-lyapunov-stable-dfe.md).
- The number of endemic equilibria: [At most three endemic equilibria](encard-set-of-is-endemic-equilibrium-le.md), [Unique endemic equilibrium when isolation is perfect](exists-unique-is-endemic-equilibrium-of.md), [Two endemic equilibria](encard-set-of-is-endemic-equilibrium-two.md) and [Three endemic equilibria](encard-set-of-is-endemic-equilibrium-thr.md).
- Stability of the endemic equilibrium (the source's Proposition 5 and Theorem 6): [Stability of the endemic equilibrium for small behavioral sensitivities](exists-is-locally-asymptotically-stable.md) and [Stability of the endemic equilibrium for fast return from isolation](exists-is-locally-asymptotically-stable-2.md).
- The uniform kernel and the reporting delay: [The characteristic function of the linearization at an endemic equilibrium](exists-char-fun-eq-det-linearization.md), [Purely imaginary root pairs of the characteristic function](crossing-fun-eq-zero-iff-pair.md) and [Crossing direction of purely imaginary roots](re-deriv-root-sign.md).

## Expansion

At the disease-free state $f * I = 0$, so $g_1 = g_2 = 0$, $V = Q = 0$ and $S = b/\mu$; the next-generation matrix is scalar, $F V^{-1} = (b\beta/\mu)/(\gamma + \mu)$. Endemic equilibria satisfy $\beta \overline S + \sigma\beta \overline Q = \gamma + \mu$, and eliminating $\overline S, \overline V, \overline Q$ yields a cubic-type equation in $\overline I$ because $h$ is rational in $\overline I$, which explains up to three equilibria.

## Sources

- Mehdi Bouziane, Silia Bercisse, Abdennasser Chekroun, Simon Girel, "How delay, isolation and vaccination shape epidemic waves: a bifurcation approach in mathematical epidemiology", arXiv (2026). Model assumptions (A1)–(A4) and system (sysmprinciple), next-generation computation of $R_0$, Theorems 1–4, Propositions 5, 7 and 8, Theorem 6. <https://doi.org/10.48550/arXiv.2603.24107>. Published version: Journal of Applied Mathematics and Computing 72(3) (2026), article 112, <https://doi.org/10.1007/s12190-026-02765-4>; locators above refer to the arXiv version.
