# Horseshoe under strong seasonal forcing

This page considers an SI model with logistic susceptibles, pulse vaccination of a fraction $p$ of the susceptibles every $T$ time units, and a seasonally forced transmission rate. It asks whether vaccination coverage that is too low, combined with strong seasonality, makes the dynamics chaotic.

**Model.** Susceptibles $S$ grow logistically and infectives $I$ are removed at rate $\sigma + g$ (disease mortality plus recovery). Every $T > 0$ time units a fraction $p \in [0,1]$ of the susceptibles is vaccinated:

$$\dot S = S(A - S) - \beta_\gamma(t)\,IS, \qquad \dot I = \beta_\gamma(t)\,IS - (\sigma + g)I \qquad (t \ne nT),$$

$$S(nT) = (1-p)\,S(nT^-), \qquad I(nT) = I(nT^-),$$

with $A \in (0,1]$ and $\beta_\gamma(t) = \beta_0\big(1 + \gamma\Psi(\omega t)\big)$. Here $\beta_0 > 0$ is the transmission rate without seasonality, $\gamma \ge 0$ is the amplitude and $\omega > 0$ the frequency of the forcing, and $\Psi$ is periodic (seasonal forcing). Let $S_c = (\sigma + g)/\beta_0$ be the critical susceptible level.

The disease-free periodic solution $(\mathcal S, 0)$, with $\mathcal S$ the disease-free periodic susceptibles, is given, for $nT \le t < (n+1)T$, by

$$\mathcal S(t) = \frac{A\big[e^{AT}(1-p) - 1\big]}{e^{AT}(1-p) - 1 + p\,e^{A(T - (t - nT))}}.$$

The seasonal threshold is defined from it as

$$p_2^{\mathrm{seas}}(T) = 1 - \exp\Big[-\Big((A - S_c)T + \gamma\int_0^T \Psi(\omega t)\,\mathcal S(t)\,dt\Big)\Big].$$

**(C4).** $\Psi : \mathbb R \to [0,\infty)$ is $\tau$-periodic for some $\tau > 0$, so the forcing $t \mapsto \Psi(\omega t)$ has period $\tau/\omega$. In addition, $\frac1\tau\int_0^\tau\beta_\gamma(t)\,dt>0$ for the values of $\gamma$ considered, and $\Psi$ has at least two non-degenerate critical points per period.

An embedding $F$ of a cross-section $M$, which the source assumes diffeomorphic to a circloid, has a horseshoe if, for some $N, n \in \mathbb N$, the map $F^N$ has a uniformly hyperbolic invariant set $\Upsilon$ on which $F^N$ is topologically conjugate to the full shift on $n$ symbols. The flow has a suspended topological horseshoe if its first-return map to a cross-section has a horseshoe.

**Theorem.** Assume (C4). If $0 < p < p_2^{\mathrm{seas}}(T)$, $T$ is an integer multiple of the forcing period, and $\gamma$ is large enough, the flow has a suspended topological horseshoe; in particular it has positive topological entropy.

## Depends on

- [Disease-free periodic susceptibles](disease-free.md)
- [Epidemic critical threshold](critical-level.md)

## Proof depends on

- [Theorem A (4): permanence below the transcritical curve](permanent-of-lt-p.md)
- The theory of strange attractors for periodically kicked limit cycles (Wang and Young, 2003, Section 3.2) and the routes to chaos of Anishchenko et al., which the source applies; no page on main.

## Sources

- João P. S. Maurício de Carvalho, Alexandre A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv (2023). Sections 3.1–3.4 (model, $S_c$), Section 3.2 ((C4)), Section 3.5 (Definition 4, Theorem B). <https://doi.org/10.48550/arXiv.2312.02306>. Published version: Communications in Nonlinear Science and Numerical Simulation 139 (2024), article 108272, <https://doi.org/10.1016/j.cnsns.2024.108272>; locators refer to arXiv:2312.02306v2.
