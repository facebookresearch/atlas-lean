# Well-posedness of the mean-field neuron equation

This page concerns the mean-field limit of networks of FitzHugh–Nagumo or Hodgkin–Huxley neurons with chemical synapses. The limit has one stochastic system per population, driven by mean synaptic variables. It asks whether this McKean–Vlasov system has unique solutions on every time interval, and whether its gating and synaptic variables stay in $[0, 1]$.

**Setting.** Neurons are split into $P$ populations, and population $\alpha$ has $N_\alpha$ neurons. The limit state of population $\alpha$ is $(V^\alpha, q^\alpha, y^\alpha)$, with these parts:

- the membrane potential $V^\alpha$;
- the recovery variable $q^\alpha = w^\alpha$ (FitzHugh–Nagumo) or the gating variables $q^\alpha = (n^\alpha, m^\alpha, h^\alpha)$ (Hodgkin–Huxley);
- the fraction $y^\alpha$ of available neurotransmitter.

Synapses are chemical, with reversal potentials $\bar V_{\alpha\gamma}$ and maximal conductances fluctuating around $\bar J_{\alpha\gamma}$ with intensity $\sigma^J_{\alpha\gamma}$. In the network, a neuron of population $\alpha$ feels population $\gamma$ through the average $\frac{1}{N_\gamma}\sum_{j:\,p(j)=\gamma} y^j_t$, where $p(j)$ is the population of neuron $j$.

The **mean-field equation** replaces each such average by $\mathbb E[y^\gamma_t]$. It is the system, for $\alpha = 1, \dots, P$,

$$\begin{aligned}
dV^\alpha_t &= F_\alpha(t, V^\alpha_t, q^\alpha_t)\,dt - \sum_\gamma (V^\alpha_t - \bar V_{\alpha\gamma})\,\mathbb E[y^\gamma_t]\,\big(\bar J_{\alpha\gamma}\,dt + \sigma^J_{\alpha\gamma}\,dB^{\alpha\gamma}_t\big) + \sigma_\alpha\,dW^{\alpha,V}_t,\\
dy^\alpha_t &= \big(a^\alpha_r S_\alpha(V^\alpha_t)(1 - y^\alpha_t) - a^\alpha_d\, y^\alpha_t\big)\,dt + \sqrt{\big|a^\alpha_r S_\alpha(V^\alpha_t)(1 - y^\alpha_t) + a^\alpha_d\, y^\alpha_t\big|}\;\chi(y^\alpha_t)\,dW^{\alpha,y}_t,
\end{aligned}$$

coupled with $dw^\alpha_t = c_\alpha(V^\alpha_t + a_\alpha - b_\alpha w^\alpha_t)\,dt$, or with

$$dx^\alpha_t = \big(\rho_x(V^\alpha_t)(1 - x^\alpha_t) - \zeta_x(V^\alpha_t)\,x^\alpha_t\big)\,dt + \sqrt{\big|\rho_x(V^\alpha_t)(1 - x^\alpha_t) + \zeta_x(V^\alpha_t)\,x^\alpha_t\big|}\;\chi(x^\alpha_t)\,dW^{\alpha,x}_t, \qquad x = n, m, h.$$

The symbols in these equations are as follows.

- $F_\alpha$ is the drift of the membrane potential, given by the FitzHugh–Nagumo or the Hodgkin–Huxley vector field of population $\alpha$.
- $\sigma_\alpha$ is the intensity of the noise on the membrane potential.
- $S_\alpha$ gives the concentration of transmitter that a presynaptic spike releases into the synaptic cleft.
- $a^\alpha_r$ and $a^\alpha_d$ are constant rates of the synaptic kinetics.
- $\rho_x$ and $\zeta_x$ are the opening and closing rates of the gates $x = n, m, h$.
- $\chi$ is a cut-off function in the diffusion coefficients.
- $c_\alpha, a_\alpha, b_\alpha$ are constant parameters of the recovery variable.

The Brownian motions $B^{\alpha\gamma}$, $W^{\alpha,V}$, $W^{\alpha,y}$ and $W^{\alpha,x}$ are independent.

**Cox–Ingersoll–Ross conductances.** In the second model, the maximal conductances are processes with

$$dJ^{\alpha\gamma}_t = \theta_{\alpha\gamma}(\bar J_{\alpha\gamma} - J^{\alpha\gamma}_t)\,dt + \sigma^J_{\alpha\gamma}\sqrt{J^{\alpha\gamma}_t}\,dB^{\alpha\gamma}_t.$$

Here $\theta_{\alpha\gamma}$ is a constant mean-reversion rate. In the equation of $V^\alpha$, the term $\bar J_{\alpha\gamma}\,dt + \sigma^J_{\alpha\gamma}\,dB^{\alpha\gamma}_t$ is replaced by $J^{\alpha\gamma}_t\,dt$.

**Hypotheses.** For every population $\alpha$:

- (A1) $\chi$ is bounded and Lipschitz with compact support in $(0, 1)$. The functions $\rho_x, \zeta_x$ are Lipschitz and bounded, and $\rho_x(v) \wedge \zeta_x(v) \ge \nu > 0$ for all $v$, for a constant $\nu$.
- (A2) $S_\alpha(v) = C/(1 + e^{-\lambda(v - \delta)})$ with $C, \lambda, \delta > 0$, and $a^\alpha_r, a^\alpha_d > 0$.
- (A3) $F_\alpha$ is continuous, one-sided Lipschitz in $v$ and Lipschitz in $q$. There are $L > 0$ and $M \ge 0$ with $\big(F_\alpha(t, v, q) - F_\alpha(t, v', q)\big)(v - v') \le L(v - v')^2 - M(v, v')(v - v')^2$ and $|F_\alpha(t, v, q) - F_\alpha(t, v, q')| \le L\|q - q'\|$ for $t \in [0, T]$.
- (A4) The initial conditions are independent and identically distributed within each population. $V^\alpha_0$ has moments of every order, and $y^\alpha_0$ and the gating variables take values in $[0, 1]$.

The FitzHugh–Nagumo drift $F_\alpha(v, w) = -\tfrac13 v^3 + v - w$ satisfies (A3) with $L = 1$ and $M(v, v') = \tfrac13(|v| - |v'|)^2$.

**Theorem.** Under (A1)–(A4), for every $T > 0$, the systems ($\alpha = 1, \dots, P$) making up the mean-field equation have unique pathwise solutions on $[0, T]$. Their components $y^\alpha$, $n^\alpha$, $m^\alpha$, $h^\alpha$ take values in $[0, 1]$ for all $t \in [0, T]$. The same holds when the maximal conductances are the positive Cox–Ingersoll–Ross processes $J^{\alpha\gamma}$ above, in place of the white-noise fluctuation. In that case their initial laws are supported in $(0, \infty)$ and have moments of every order.

The classical Hodgkin–Huxley drift does not satisfy (A3). The source states that the result extends to it by adding standard localisation arguments, but it does not write them out.

## Depends on

- [The FitzHugh–Nagumo vector field](../../../fitzhugh-nagumo-model/field.md)
- [The Hodgkin–Huxley vector field](../../../hodgkin-huxley-model/field.md)

## Proof depends on

- [Well-posedness of conductance-based networks](well-posedness-of-conductance-based-networks.md)

## Expansion

Local Lipschitz continuity of the coefficients, with linear growth of the interaction and monotone growth of the drift, does not make a mean-field equation well posed. For a bounded, locally Lipschitz $\phi$, the equation $Z_t = Z_0 + \int_0^t \mathbb E\,\phi(Z_s)\,ds$ has several solutions for suitable $\phi$ and $Z_0$. This counterexample fails here for two reasons. First, the law enters only through $\mathbb E[y^\gamma_t]$, a bounded functional that depends Lipschitz-continuously on the law. Second, $F_\alpha$ is one-sided Lipschitz, not merely locally Lipschitz.

The variables $y$, $n$, $m$, $h$ stay in $[0, 1]$, because $\chi$ vanishes outside $(0, 1)$ and the drift points inward at $0$ and $1$.

For existence and uniqueness, freeze $\mathbb E[y^\gamma_t]$ as a continuous function and solve the resulting system. Then let $\Phi$ send a law $\pi$ on path space to the law of the solution driven by $\bar y^{(\pi)}_t = \mathbb E_\pi[y^\gamma_t]$, the mean of the synaptic coordinate under $\pi$.

The source's Eq. (8) writes $\mathbb E[y^\gamma_t]$ in closed form through $\mathbb E[S_\gamma(V^\gamma_s)]$ alone. That is valid only if $\mathbb E[S_\gamma(V^\gamma_s)\,y^\gamma_s] = \mathbb E[S_\gamma(V^\gamma_s)]\,\mathbb E[y^\gamma_s]$. Taking expectations in the $y$-equation gives $\frac{d}{dt}\mathbb E[y^\gamma_t] = a^\gamma_r\,\mathbb E[S_\gamma(V^\gamma_t)(1 - y^\gamma_t)] - a^\gamma_d\,\mathbb E[y^\gamma_t]$, which involves the joint law of $(V^\gamma_t, y^\gamma_t)$.

Coercivity ($\nu > 0$) makes the square-root diffusion coefficients Lipschitz on $[0, 1]$. With the one-sided Lipschitz bound, Itô's formula gives $W_T^2(\Phi(\pi_1), \Phi(\pi_2)) \le K_T \int_0^T W_s^2(\pi_1, \pi_2)\,ds$ in the Wasserstein-2 distance on paths. So $\Phi$ has a unique fixed point by Sznitman's argument.

## Sources

- M. Bossy, O. Faugeras, D. Talay, "Clarification and complement to 'Mean-field description and propagation of chaos in networks of Hodgkin–Huxley and FitzHugh–Nagumo neurons'", *The Journal of Mathematical Neuroscience* 5 (2015) 19. Section 4, Proposition 4.3. <https://doi.org/10.1186/s13408-015-0031-8>. PMCID: PMC4556725.
- M. Scheutzow, "Uniqueness and nonuniqueness of solutions of Vlasov–McKean equations", *Journal of the Australian Mathematical Society (Series A)* 43 (1987) 246–256, Counterexample 2. <https://doi.org/10.1017/S1446788700029384>.
- J. Baladron, D. Fasoli, O. Faugeras, J. Touboul, "Mean-field description and propagation of chaos in networks of Hodgkin–Huxley and FitzHugh–Nagumo neurons", *The Journal of Mathematical Neuroscience* 2 (2012) 10. Section 3.1 (mean-field equations, Eq. 22). Its well-posedness theorem under general locally Lipschitz hypotheses is corrected by the first source. <https://doi.org/10.1186/2190-8567-2-10>. PMCID: PMC3497713.
