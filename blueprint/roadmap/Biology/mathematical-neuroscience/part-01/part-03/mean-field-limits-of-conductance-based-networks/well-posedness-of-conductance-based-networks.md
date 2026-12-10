# Well-posedness of conductance-based networks

This page concerns finite networks of FitzHugh–Nagumo or Hodgkin–Huxley neurons. The neurons are split into populations and coupled by chemical synapses with noisy maximal conductances. It asks whether these stochastic systems have unique solutions on every time interval, and whether their gating and synaptic variables stay in $[0, 1]$.

**Network.** Neurons are split into $P$ populations. Population $\alpha$ has $N_\alpha$ neurons, and $p(i)$ is the population of neuron $i$. The state of neuron $i$ is $(V^i, q^i, y^i)$: the membrane potential $V^i$, the recovery variable $q^i = w^i$ (FitzHugh–Nagumo) or the gating variables $q^i = (n^i, m^i, h^i)$ (Hodgkin–Huxley), and the fraction $y^i$ of available neurotransmitter. Synapses are chemical, with reversal potentials $\bar V_{\alpha\gamma}$ and maximal conductances fluctuating around $\bar J_{\alpha\gamma}$ with intensity $\sigma^J_{\alpha\gamma}$. For neuron $i$ in population $\alpha = p(i)$:

$$\begin{aligned}
dV^i_t &= F_\alpha(t, V^i_t, q^i_t)\,dt - \sum_\gamma (V^i_t - \bar V_{\alpha\gamma})\,\frac{1}{N_\gamma}\sum_{j:\,p(j)=\gamma} y^j_t\,\big(\bar J_{\alpha\gamma}\,dt + \sigma^J_{\alpha\gamma}\,dB^{i\gamma}_t\big) + \sigma_\alpha\,dW^{i,V}_t,\\
dy^i_t &= \big(a^\alpha_r S_\alpha(V^i_t)(1 - y^i_t) - a^\alpha_d\, y^i_t\big)\,dt + \sqrt{\big|a^\alpha_r S_\alpha(V^i_t)(1 - y^i_t) + a^\alpha_d\, y^i_t\big|}\;\chi(y^i_t)\,dW^{i,y}_t,
\end{aligned}$$

coupled with $dw^i_t = c_\alpha(V^i_t + a_\alpha - b_\alpha w^i_t)\,dt$, or with

$$dx^i_t = \big(\rho_x(V^i_t)(1 - x^i_t) - \zeta_x(V^i_t)\,x^i_t\big)\,dt + \sqrt{\big|\rho_x(V^i_t)(1 - x^i_t) + \zeta_x(V^i_t)\,x^i_t\big|}\;\chi(x^i_t)\,dW^{i,x}_t, \qquad x = n, m, h.$$

The symbols in these equations are as follows.

- $F_\alpha$ is the drift of the membrane potential, given by the FitzHugh–Nagumo or the Hodgkin–Huxley vector field of population $\alpha$.
- $\sigma_\alpha$ is the intensity of the noise on the membrane potential.
- $S_\alpha$ gives the concentration of transmitter that a presynaptic spike releases into the synaptic cleft.
- $a^\alpha_r$ and $a^\alpha_d$ are constant rates of the synaptic kinetics.
- $\rho_x$ and $\zeta_x$ are the opening and closing rates of the gates $x = n, m, h$.
- $\chi$ is a cut-off function in the diffusion coefficients.
- $c_\alpha, a_\alpha, b_\alpha$ are constant parameters of the recovery variable.

The Brownian motions $W^{i,V}$, $W^{i,y}$, $W^{i,x}$ and $B^{i\gamma}$ are all independent. $B^{i\gamma}$ is the noise on the maximal conductances.

**Cox–Ingersoll–Ross conductances.** In the second model, the maximal conductance from population $\gamma$ to neuron $i$ is a process $J^{i\gamma}_t$ with

$$dJ^{i\gamma}_t = \theta_{\alpha\gamma}(\bar J_{\alpha\gamma} - J^{i\gamma}_t)\,dt + \sigma^J_{\alpha\gamma}\sqrt{J^{i\gamma}_t}\,dB^{i\gamma}_t.$$

Here $\theta_{\alpha\gamma}$ is a constant mean-reversion rate. In the equation of $V^i$, the term $\bar J_{\alpha\gamma}\,dt + \sigma^J_{\alpha\gamma}\,dB^{i\gamma}_t$ is replaced by $J^{i\gamma}_t\,dt$.

**Hypotheses.** For every population $\alpha$:

- (A1) $\chi$ is bounded and Lipschitz with compact support in $(0, 1)$. The functions $\rho_x, \zeta_x$ are strictly positive, Lipschitz and bounded.
- (A2) $S_\alpha(v) = C/(1 + e^{-\lambda(v - \delta)})$ with $C, \lambda, \delta > 0$, and $a^\alpha_r, a^\alpha_d > 0$.
- (A3) $F_\alpha$ is continuous, one-sided Lipschitz in $v$ and Lipschitz in $q$. There are $L > 0$ and $M \ge 0$ with $\big(F_\alpha(t, v, q) - F_\alpha(t, v', q)\big)(v - v') \le L(v - v')^2 - M(v, v')(v - v')^2$ and $|F_\alpha(t, v, q) - F_\alpha(t, v, q')| \le L\|q - q'\|$ for $t \in [0, T]$.
- (A4) The initial conditions are independent and identically distributed within each population. $V^\alpha_0$ has moments of every order, and $y^\alpha_0$ and the gating variables take values in $[0, 1]$.

The FitzHugh–Nagumo drift $F_\alpha(v, w) = -\tfrac13 v^3 + v - w$ satisfies (A3) with $L = 1$ and $M(v, v') = \tfrac13(|v| - |v'|)^2$.

**Theorem.** Under (A1)–(A4), for every $T > 0$ the network system has unique pathwise solutions on $[0, T]$, and its components $y^i$, $n^i$, $m^i$, $h^i$ take values in $[0, 1]$ for all $t \in [0, T]$. The same holds when the maximal conductances are the positive Cox–Ingersoll–Ross processes $J^{i\gamma}$ above, in place of the white-noise fluctuation. In that case their initial laws are supported in $(0, \infty)$ and have moments of every order.

The classical Hodgkin–Huxley drift does not satisfy (A3). The source states that the result extends to it by adding standard localisation arguments, but it does not write them out.

## Depends on

- [The FitzHugh–Nagumo vector field](../../../fitzhugh-nagumo-model/field.md)
- [The Hodgkin–Huxley vector field](../../../hodgkin-huxley-model/field.md)

## Proof depends on

None.

## Expansion

The coefficients are locally Lipschitz, because $\lambda_1(1 - z) + \lambda_2 z > 0$ on $[0, 1]$ for $\lambda_1, \lambda_2 > 0$. So pathwise solutions exist up to explosion. The one-sided Lipschitz bound and Itô's formula bound the moments of the membrane potential, so there is no explosion.

The variables $y$, $n$, $m$, $h$ stay in $[0, 1]$, because $\chi$ vanishes outside $(0, 1)$ and the drift points inward at $0$ and $1$. Itô's formula applied to a smooth approximation of $\mathbf 1_{(-\infty, 0)}$ shows that the negative part is indistinguishable from $0$, and likewise above $1$.

## Sources

- M. Bossy, O. Faugeras, D. Talay, "Clarification and complement to 'Mean-field description and propagation of chaos in networks of Hodgkin–Huxley and FitzHugh–Nagumo neurons'", *The Journal of Mathematical Neuroscience* 5 (2015) 19. Section 4, Proposition 4.1. <https://doi.org/10.1186/s13408-015-0031-8>. PMCID: PMC4556725.
- J. Baladron, D. Fasoli, O. Faugeras, J. Touboul, "Mean-field description and propagation of chaos in networks of Hodgkin–Huxley and FitzHugh–Nagumo neurons", *The Journal of Mathematical Neuroscience* 2 (2012) 10. Section 2 (network models). Its well-posedness theorem under general locally Lipschitz hypotheses is corrected by the first source. <https://doi.org/10.1186/2190-8567-2-10>. PMCID: PMC3497713.
