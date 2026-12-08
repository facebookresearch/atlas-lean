# Well-posedness of the HH/FHN mean-field system

This page is about the mean-field limit system of a multi-population network of FitzHugh–Nagumo (FHN) or Hodgkin–Huxley (HH) neurons with sign-preserving synaptic conductances. It asks whether this limit system, in which each neuron feels the expected proportion of available neurotransmitter of every population, is well defined.

**Mean-field system.** Neurons are divided into populations $\alpha \in \mathcal P$. For each population $\alpha$ the state $R^\alpha = (V^\alpha, (J^{\alpha\gamma})_\gamma, y^\alpha, \mathbf x^\alpha)$ consists of a membrane potential $V^\alpha_t$, maximal synaptic conductances $J^{\alpha\gamma}_t$ ($\gamma \in \mathcal P$), a proportion $y^\alpha_t$ of available neurotransmitter, and either the recovery variable $\mathbf x^\alpha = (w^\alpha)$ of the [FitzHugh–Nagumo model](../../../fitzhugh-nagumo-model/README.md) or the gating variables $\mathbf x^\alpha = (n^\alpha, m^\alpha, h^\alpha)$ of the [Hodgkin–Huxley model](../../../hodgkin-huxley-model/README.md). With sign-preserving conductances, the mean-field system is, for all $\alpha \in \mathcal P$,

$$\begin{aligned}
dV^\alpha_t &= F_\alpha(t, V^\alpha_t, \mathbf x^\alpha_t)\,dt - \sum_{\gamma\in\mathcal P}(V^\alpha_t - \overline V^{\alpha\gamma})\,J^{\alpha\gamma}_t\,\mathbb E[y^\gamma_t]\,dt + \sigma_\alpha\,dW^{\alpha,V}_t,\\
dJ^{\alpha\gamma}_t &= \theta_{\alpha\gamma}\big(\bar J^{\alpha\gamma} - J^{\alpha\gamma}_t\big)\,dt + \sigma^J_{\alpha\gamma}\sqrt{J^{\alpha\gamma}_t}\,dB^{\alpha\gamma}_t,\\
dy^\alpha_t &= \big(a^\alpha_r S_\alpha(V^\alpha_t)(1 - y^\alpha_t) - a^\alpha_d y^\alpha_t\big)\,dt + \sqrt{\big|a^\alpha_r S_\alpha(V^\alpha_t)(1 - y^\alpha_t) + a^\alpha_d y^\alpha_t\big|}\;\chi(y^\alpha_t)\,dW^{\alpha,y}_t,
\end{aligned}$$

coupled with $dw^\alpha_t = c_\alpha(V^\alpha_t + a_\alpha - b_\alpha w^\alpha_t)\,dt$ (FitzHugh–Nagumo) or, for $x = n, m, h$ (Hodgkin–Huxley),

$$dx^\alpha_t = \big(\rho_x(V^\alpha_t)(1 - x^\alpha_t) - \zeta_x(V^\alpha_t)x^\alpha_t\big)\,dt + \sqrt{\big|\rho_x(V^\alpha_t)(1 - x^\alpha_t) + \zeta_x(V^\alpha_t)x^\alpha_t\big|}\;\chi(x^\alpha_t)\,dW^{\alpha,x}_t.$$

Here $\mathbb E$ is expectation, $F_\alpha$ is the intrinsic drift of the membrane potential, $\overline V^{\alpha\gamma}$ is the synaptic reversal potential, $\bar J^{\alpha\gamma}$ is the mean maximal conductance to which $J^{\alpha\gamma}$ reverts at rate $\theta_{\alpha\gamma}$ with noise intensity $\sigma^J_{\alpha\gamma}$, $\sigma_\alpha$ is the noise intensity of the potential, $a^\alpha_r$ and $a^\alpha_d$ are the rise and decay rates of the synaptic variable, $S_\alpha$ is the concentration of released transmitter, $\rho_x$ and $\zeta_x$ are the rate functions of the gating variable $x$, $\chi$ is a cut-off function, and $a_\alpha, b_\alpha, c_\alpha$ are the FitzHugh–Nagumo parameters. All Brownian motions $W^{\alpha,V}, B^{\alpha\gamma}, W^{\alpha,y}, W^{\alpha,x}$ are independent, all quantities without a time index are constant parameters, and $T > 0$ is a finite time horizon.

**Hypotheses.**
1. $\chi$ is bounded and Lipschitz with compact support in $(0,1)$; $\rho_x, \zeta_x$ are strictly positive, Lipschitz and bounded.
2. $S_\alpha(v) = C/(1 + e^{-\lambda(v - \delta)})$ with positive $C, \lambda, \delta$ depending on $\alpha$, and $a^\alpha_r, a^\alpha_d > 0$.
3. $F_\alpha$ is continuous, one-sided Lipschitz in $v$ and Lipschitz in $\mathbf x$: there are $L > 0$ and a positive map $M(v, v')$ with $(F_\alpha(t,v,\mathbf x) - F_\alpha(t,v',\mathbf x))(v - v') \le L(v - v')^2 - M(v,v')(v - v')^2$ and $|F_\alpha(t,v,\mathbf x) - F_\alpha(t,v,\mathbf x')| \le L\|\mathbf x - \mathbf x'\|$, where $\|\cdot\|$ is the Euclidean norm. The FitzHugh–Nagumo drift $F_\alpha(v, w) = -\tfrac13v^3 + v - w$ satisfies this with $L = 1$ and $M(v,v') = \tfrac13(|v| - |v'|)^2$.
4. The initial conditions are i.i.d. within each population; $V_0$ and $J_0$ have moments of every order, the laws of $y_0, n_0, m_0, h_0$ are supported in $[0,1]$, and that of $J_0$ in $(0,\infty)$.
5. (Coercivity) $\rho_x(v) \wedge \zeta_x(v) \ge \nu > 0$ for all $v$, for some $\nu$, where $\wedge$ denotes the minimum.

**Theorem.** *Mean-field equation.* Under hypotheses 1–5, the mean-field system has a unique pathwise solution on every interval $[0,T]$, and $y^\alpha, n^\alpha, m^\alpha, h^\alpha$ take values in $[0,1]$.

The original paper of Baladron, Fasoli, Faugeras and Touboul states this result for general networks with locally Lipschitz intrinsic dynamics; the refereed correction of Bossy, Faugeras and Talay shows that its proof "involves an erroneous management of hitting times in combination with a truncation technique, and the limit system may not be well-defined under the too general hypothesis used by the authors", and proves the statement above for the FitzHugh–Nagumo and Hodgkin–Huxley networks only.

## Proof sketch

The functions $\chi$ vanishing outside $(0,1)$ and the signs of the drifts at $0$ and $1$ keep the proportions $y, n, m, h$ in $[0,1]$, which makes the square-root diffusion coefficients locally Lipschitz where they matter. Existence and pathwise uniqueness of the mean-field equation extend Sznitman's fixed-point method on path space; the one-sided Lipschitz condition replaces global Lipschitz continuity of the cubic or Hodgkin–Huxley drift.

## Sources

- Mireille Bossy, Olivier Faugeras and Denis Talay, "Clarification and Complement to 'Mean-Field Description and Propagation of Chaos in Networks of Hodgkin–Huxley and FitzHugh–Nagumo Neurons'", *The Journal of Mathematical Neuroscience* 5 (2015), 19, <https://doi.org/10.1186/s13408-015-0031-8>. Preprint version: arXiv:1412.7728v5 (2015), Proposition 4.3 (well-posedness of the mean-field system under the coercivity condition), <https://doi.org/10.48550/arXiv.1412.7728>.
- Javier Baladron, Diego Fasoli, Olivier Faugeras and Jonathan Touboul, "Mean-field description and propagation of chaos in networks of Hodgkin-Huxley and FitzHugh-Nagumo neurons", *The Journal of Mathematical Neuroscience* 2 (2012), 10, <https://doi.org/10.1186/2190-8567-2-10>. Preprint version: arXiv:1110.4294 (2011), section "Convergence of the network equations to the mean-field equations and properties of those equations" (the general form whose proof the correction above repairs only for these two models), <https://doi.org/10.48550/arXiv.1110.4294>.
