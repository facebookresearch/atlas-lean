# Unforced pulse-vaccination bifurcation diagram

This page covers an SI model with logistic susceptibles and pulse vaccination but no seasonal forcing. It describes how the long-term behaviour depends on the vaccinated fraction $p$ and on the time $T$ between pulses, and it gives the basic reproduction number of the pulsed system.

**Model.** Susceptibles $S$ grow logistically and infectives $I$ are removed at rate $\sigma + g$ (disease mortality plus recovery). Every $T > 0$ time units a fraction $p \in [0,1]$ of the susceptibles is vaccinated. With no seasonality, $\gamma = 0$, so the transmission rate $\beta_\gamma(t) = \beta_0\big(1 + \gamma\Psi(\omega t)\big)$ is the constant $\beta_0 > 0$:

$$\dot S = S(A - S) - \beta_0\,IS, \qquad \dot I = \beta_0\,IS - (\sigma + g)I \qquad (t \ne nT),$$

$$S(nT) = (1-p)\,S(nT^-), \qquad I(nT) = I(nT^-),$$

with $A \in (0,1]$. Let $S_c = (\sigma + g)/\beta_0$ be the critical susceptible level and $\mathcal R_0 = A\beta_0/(\sigma + g) = A/S_c$. The endemic equilibrium is $(S, I) = \big(S_c, (A - S_c)/\beta_0\big)$. The system is permanent if there are positive constants $c_1, c_2, C_1, C_2$ such that, for every solution with $S_0, I_0 > 0$, there is a time $T_0 > 0$ (which may depend on the solution) with $c_1 \le S(t) \le C_1$ and $c_2 \le I(t) \le C_2$ for all $t \ge T_0$.

**Theorem.** (no seasonality, $\gamma = 0$, $A > S_c$) Define $p_1(T) = 1 - e^{-AT}$ and $p_2(T) = 1 - e^{-(A - S_c)T}$, so that $0 < p_2(T) < p_1(T)$. (1) If $p \in (p_1(T), 1]$, every solution converges to the trivial periodic solution $(S,I) = (0,0)$. (2) If $p \in (p_2(T), p_1(T))$, every solution with $S_0 > 0$ converges to a nontrivial disease-free periodic solution $(\mathcal S, 0)$. (3) If $p \in (0, p_2(T))$, the system is permanent and every solution with $S_0, I_0 > 0$ converges to an endemic periodic solution $(\mathcal S, \mathcal I)$; for $p = 0$ it converges to the endemic equilibrium. (4) The curves $p = p_1(T)$ and $p = p_2(T)$ are saddle-node and transcritical bifurcation curves, respectively. (5) For $p \in [0,1)$, the basic reproduction number of the pulsed system is $\mathcal R_p = \mathcal R_0\big[\frac{\ln(1-p)}{AT} + 1\big]$, and $\mathcal R_p > 1$ if and only if $p < p_2(T)$.

## Expansion

Between pulses the disease-free subsystem is the logistic equation. That equation is solvable in closed form, so the stroboscopic (period-$T$) map of $S$ is explicit. Its nontrivial fixed point exists iff $(1-p)e^{AT} > 1$, i.e. $p < p_1(T)$, which gives the saddle-node curve. Linearizing the $I$ equation along $(\mathcal S, 0)$ gives the Floquet multiplier $\exp\big(\int_0^T (\beta_0 \mathcal S(t) - (\sigma+g))\,dt\big)$, and the logistic equation gives $\int_0^T \mathcal S\,dt = AT + \ln(1-p)$. The multiplier crosses $1$ exactly on $p = p_2(T)$, which is also where $\mathcal R_p = 1$. Global convergence uses monotonicity of the stroboscopic map and permanence estimates.

## Sources

- João P. S. Maurício de Carvalho, Alexandre A. Rodrigues, "Pulse vaccination in a SIR model: global dynamics, bifurcations and seasonality", arXiv (2023). Theorem A. <https://doi.org/10.48550/arXiv.2312.02306>. Published version: Communications in Nonlinear Science and Numerical Simulation 139 (2024), article 108272, <https://doi.org/10.1016/j.cnsns.2024.108272>; the locator refers to the arXiv version.
