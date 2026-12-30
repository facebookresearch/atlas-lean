# Unforced pulse-vaccination bifurcation diagram

This page covers an SI model with logistic susceptibles and pulse vaccination but no seasonal forcing. It states which bifurcations occur along the two threshold curves of its bifurcation diagram in the plane of the time $T$ between pulses and the vaccinated fraction $p$.

**Model.** Susceptibles $S$ grow logistically and infectives $I$ are removed at rate $\sigma + g$; every $T > 0$ time units a fraction $p \in [0,1]$ of the susceptibles is vaccinated, and the transmission rate is the constant $\beta_0 > 0$ (no seasonality, $\gamma = 0$):

$$\dot S = S(A - S) - \beta_0\,IS, \qquad \dot I = \beta_0\,IS - (\sigma + g)I \quad (t \ne nT), \qquad S(nT) = (1-p)\,S(nT^-), \quad I(nT) = I(nT^-),$$

with parameters and solutions as on the pages listed under Depends on. Let $S_c = (\sigma + g)/\beta_0$ be the critical susceptible level, and let $p_1(T) = 1 - e^{-AT}$ and $p_2(T) = 1 - e^{-(A - S_c)T}$ be the two threshold curves.

**Theorem.** Suppose $A > S_c$. In the bifurcation diagram in the $(T, p)$ plane, the curves $p = p_1(T)$ and $p = p_2(T)$ correspond to saddle-node and transcritical bifurcations, respectively.

## Depends on

- [Pulse-vaccinated SI model with logistic susceptibles: parameters](params-2.md)
- [Solution of the pulse-vaccinated SI model](is-solution-2.md)
- [Epidemic critical threshold](critical-level.md)
- [Saddle-node curve of the bifurcation diagram](p.md)
- [Transcritical curve of the bifurcation diagram](p-2.md)
- [Disease-free periodic susceptibles](disease-free.md)
- [Basic reproduction number without vaccination](basic-reproduction-number.md)

## Proof depends on

- [Stroboscopic map of the susceptibles without infection](strobe.md)
- [Positivity of the fixed point](fixed-point-pos-iff.md)
- [Susceptible multiplier of the trivial solution below one](floquet-susceptible-zero-lt-one-iff.md)
- [Infected multiplier of the disease-free periodic solution below one](floquet-infected-disease-free-lt-one-iff.md)
- [Lemma 7 (1)](pulse-reproduction-number-eq.md)
- [Theorem A (7)](one-lt-pulse-reproduction-number-iff.md)
- [The transcritical curve lies below the saddle-node curve](p-lt-p.md)

## Expansion

The stroboscopic map $F_S$ of the susceptibles without infection has $F_S'(0) = (1-p)e^{AT}$, which equals $1$ exactly when $p = p_1(T)$: for $p > p_1(T)$ it has no fixed point besides $0$, and for $p < p_1(T)$ a positive fixed point emerges, the initial value of the disease-free periodic solution $(\mathcal S, 0)$. The infected Floquet multiplier of $(\mathcal S, 0)$ is below $1$ exactly when $\mathcal R_p < 1$, that is, when $p > p_2(T)$, so it crosses $1$ at $p = p_2(T)$ and $(\mathcal S, 0)$ changes stability there. The regimes the two curves separate are stated on their own pages: [Theorem A (1) and (2)](tendsto-of-p-lt.md) for $p > p_1(T)$; [Theorem A (3): global convergence to the disease-free periodic solution](tendsto-disease-free-of-p-lt.md) for $p_2(T) < p < p_1(T)$; [Theorem A (4): permanence below the transcritical curve](permanent-of-lt-p.md) for $0 < p < p_2(T)$; [Theorem A (5): convergence to the endemic equilibrium without vaccination](tendsto-endemic-of-p-eq-zero.md) for $p = 0$.

## Sources

- João P. S. Maurício de Carvalho, Alexandre A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv (2023). Sections 3.1–3.4 (model, $S_c$), Theorem A (6), and its proof in the section "Proof of (6) of Theorem A". <https://doi.org/10.48550/arXiv.2312.02306>. Published version: Communications in Nonlinear Science and Numerical Simulation 139 (2024), article 108272, <https://doi.org/10.1016/j.cnsns.2024.108272>; locators refer to arXiv:2312.02306v2.
