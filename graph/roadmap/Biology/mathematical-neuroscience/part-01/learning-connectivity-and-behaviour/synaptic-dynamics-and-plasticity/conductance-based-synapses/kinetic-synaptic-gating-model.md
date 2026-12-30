# Two-state kinetic synaptic gating model

The Destexhe–Mainen–Sejnowski two-state kinetic model describes the open fraction of postsynaptic receptor channels by a first-order gating ODE driven by synaptic cleft neurotransmitter concentration, together with voltage-dependent magnesium block for NMDA receptors.

**Definition.** Let $\alpha_s > 0$ be the forward binding rate constant, $\beta_s > 0$ the unbinding rate constant, $\bar{g}_{\mathrm{syn}} \ge 0$ the maximal synaptic conductance, and $[T] : [0, \infty) \to [0, \infty)$ a locally integrable neurotransmitter concentration profile in the cleft. The *open receptor fraction* $s(t) \in [0, 1]$ satisfies the linear first-order kinetic equation

$$
\frac{ds}{dt} = \alpha_s [T](t)(1 - s) - \beta_s s, \qquad s(0) \in [0, 1],
$$

with synaptic conductance $g_{\mathrm{syn}}(t) = \bar{g}_{\mathrm{syn}} s(t)$ for voltage-independent AMPA and $\mathrm{GABA}_A$ receptors. For NMDA receptors with extracellular magnesium concentration $[\mathrm{Mg}^{2+}] \ge 0$ (in mM) and voltage $V$ (in mV), the conductance is multiplied by the Jahr–Stevens voltage-dependent block factor

$$
B(V) = \frac{1}{1 + ([\mathrm{Mg}^{2+}]/3.57)\exp(-0.062\, V)} \in (0, 1],
$$

so $g_{\mathrm{NMDA}}(t, V) = \bar{g}_{\mathrm{NMDA}}\, B(V)\, s(t)$.

**Forward invariance.** Because $\alpha_s [T](t) \ge 0$ and $\beta_s > 0$, the right-hand side is nonnegative at $s = 0$ and nonpositive at $s = 1$, so any solution starting in $[0, 1]$ remains in $[0, 1]$ for all $t \ge 0$. During a rectangular neurotransmitter pulse $[T](t) = T_{\max} > 0$, $s(t)$ approaches $s_\infty = \alpha_s T_{\max} / (\alpha_s T_{\max} + \beta_s)$ (in $(0, 1)$) with rise time constant $(\alpha_s T_{\max} + \beta_s)^{-1}$, and after the pulse ($[T] = 0$) decays exponentially with time constant $\beta_s^{-1}$.

**Solution convention.** For each prescribed $s(0) \in [0,1]$, the model calls for a trajectory that is absolutely continuous on every $[0,b]$ with $b \ge 0$ and satisfies the equation almost everywhere for $t > 0$. If $[T]$ equals a constant $q \ge 0$ almost everywhere on $[a,b]$ with $0 \le a \le b$, the pulse ($q > 0$) and decay ($q = 0$) laws for every such solution read

$$
s(t) = s_q + (s(a) - s_q)\exp\bigl(- (\alpha_s q + \beta_s)(t-a)\bigr), \qquad
s_q = \frac{\alpha_s q}{\alpha_s q + \beta_s}, \qquad a \le t \le b.
$$

The input to [Gating kinetics α(V)(1 − y) − β(V)y](../../../../hodgkin-huxley-model/gate.md) is the concentration rather than the voltage. Each conductance formula uses the maximal conductance of the receptor in question and supplies the conductance $g$ in [Synaptic Current](synaptic-current.md).

## Sources

- A. Destexhe, Z. F. Mainen, and T. J. Sejnowski, "An efficient method for computing synaptic conductances based on a kinetic model of receptor binding," *Neural Computation* 6(1) (1994), 14–18, Eqs. (2)–(5). <https://doi.org/10.1162/neco.1994.6.1.14>
- C. E. Jahr and C. F. Stevens, "Voltage dependence of NMDA-activated macroscopic conductances predicted by single-channel kinetics," *Journal of Neuroscience* 10(9) (1990), 3178–3182. <https://doi.org/10.1523/JNEUROSCI.10-09-03178.1990>
