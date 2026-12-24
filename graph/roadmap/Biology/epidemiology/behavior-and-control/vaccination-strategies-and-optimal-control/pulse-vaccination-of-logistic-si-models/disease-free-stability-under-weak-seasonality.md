# Disease-free stability under weak seasonality

This page considers an SI model with logistic susceptibles in which a fraction $p$ of the susceptibles is vaccinated every $T$ time units. It asks for which $(T, p)$ the disease-free periodic regime stays stable once the transmission rate carries a small seasonal oscillation.

**Model.** Susceptibles $S$ grow logistically and infectives $I$ are removed at rate $\sigma + g$ (disease mortality plus recovery). Every $T > 0$ time units a fraction $p \in [0,1]$ of the susceptibles is vaccinated:

$$\dot S = S(A - S) - \beta_\gamma(t)\,IS, \qquad \dot I = \beta_\gamma(t)\,IS - (\sigma + g)I \qquad (t \ne nT),$$

$$S(nT) = (1-p)\,S(nT^-), \qquad I(nT) = I(nT^-),$$

with $A \in (0,1]$ and $\beta_\gamma(t) = \beta_0\big(1 + \gamma\Psi(\omega t)\big)$. Here $\beta_0 > 0$ is the transmission rate without seasonality, $\gamma \ge 0$ is the amplitude and $\omega > 0$ the frequency of the forcing, and $\Psi$ is periodic (seasonal forcing). Let $S_c = (\sigma + g)/\beta_0$ be the critical susceptible level and $p_1(T) = 1 - e^{-AT}$ the saddle-node curve, as defined on the pages listed under Depends on.

For $p < p_1(T)$ the system has the disease-free $T$-periodic solution $(\mathcal S, 0)$, with $\mathcal S$ the disease-free periodic susceptibles, which does not depend on the transmission rate. For $nT \le t < (n+1)T$, $n \in \mathbb N$, it is given by

$$\mathcal S(t) = \frac{A\big[e^{AT}(1-p) - 1\big]}{e^{AT}(1-p) - 1 + p\,e^{A(T - (t - nT))}}.$$

Let $\varphi(t, y_0)$ denote the solution starting at $y_0$. A $T$-periodic solution through $x_0$ is stable if, for every neighbourhood $V$ of $x_0$, there is a neighbourhood $W \subset V$ of $x_0$ with $\varphi(kT, y_0) \in V$ for all $y_0 \in W$ and $k \in \mathbb N$. It is asymptotically stable if it is stable and some neighbourhood of $x_0$ contains only points $y_0$ with $\varphi(kT, y_0) \to x_0$ as $k \to \infty$.

**Proposition.** Let $A > S_c$. For $\gamma, \omega > 0$ small, the disease-free periodic solution $(\mathcal S, 0)$ is asymptotically stable if and only if $p_2^{\mathrm{seas}}(T) < p < p_1(T)$, where $p_2^{\mathrm{seas}}(T) = 1 - \exp\Big[-\Big((A - S_c)T + \gamma\int_0^T \Psi(\omega t)\,\mathcal S(t)\,dt\Big)\Big]$.

## Depends on

- [Disease-free periodic susceptibles](disease-free.md)
- [Epidemic critical threshold](critical-level.md)
- [Saddle-node curve of the bifurcation diagram](p.md)

## Proof depends on

- [Stroboscopic map of the susceptibles without infection](strobe.md)
- [Positivity of the fixed point](fixed-point-pos-iff.md)
- [Infected Floquet multiplier of the disease-free periodic solution](floquet-infected-disease-free.md)
- [Susceptible multiplier of the disease-free periodic solution below one](floquet-susceptible-disease-free-lt-one.md)
- [Mean of the disease-free solution](interval-integral-disease-free.md)

## Sources

- João P. S. Maurício de Carvalho, Alexandre A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv (2023). Section 2.2 (stability of periodic solutions), Sections 3.1–3.4 (model, $S_c$), Section 3.5 (Corollary 1). <https://doi.org/10.48550/arXiv.2312.02306>. Published version: Communications in Nonlinear Science and Numerical Simulation 139 (2024), article 108272, <https://doi.org/10.1016/j.cnsns.2024.108272>; locators refer to arXiv:2312.02306v2.
