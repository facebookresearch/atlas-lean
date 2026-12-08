# Synchronizing conductance for a neuron pair

This page looks at two leaky integrate-and-fire neurons that share the same voltage under one common light-gated conductance. It asks which conductance keeps the two voltages equal, and when that conductance carries both neurons together to the spike threshold.

**Model.** An uncoupled ensemble of leaky integrate-and-fire neurons is driven by one common,
nonnegative light-gated conductance $g_C(t) \ge 0$:

$$\frac{dv_k}{dt} = -\alpha_k v_k + g_C(t)\, \beta_k (E - v_k), \qquad k = 1, \dots, N,$$

where $v_k$ is the membrane potential of neuron $k$, $\alpha_k > 0$ is the leak rate, $\beta_k > 0$ the neuron's sensitivity to the light, and the
channel reversal potential $E$ exceeds the spike threshold $v_T$; when $v_k$ reaches $v_T$ the neuron
spikes and resets to $0$. Here $N = 2$, labelled so that $\alpha_1 > \alpha_2$. The necessary condition is
$(\alpha_1 - \alpha_2)/(\beta_1 - \beta_2) > 0$, that is, $\beta_1 > \beta_2$. The sufficient condition is
$\alpha_1/\beta_1 > \alpha_2/\beta_2$. When $v_1 = v_2$, the common voltage is written $v(t)$.

**Lemma.** If the two neurons share a voltage $v_1 = v_2 = v^* \in (0, E)$, the
conductance

$$g^* = \frac{\alpha_2 - \alpha_1}{\beta_2 - \beta_1}\cdot\frac{v^*}{E - v^*}$$

makes the voltage difference $v_2 - v_1$ stationary at that voltage, and $g^* > 0$ by the necessary
condition ($\alpha_1 > \alpha_2$ and $\beta_1 > \beta_2$). At $g_C = g^*$ the common voltage changes at
rate $v^*(\alpha_1\beta_2 - \alpha_2\beta_1)/(\beta_1 - \beta_2)$, so it rises exactly when the
sufficient condition holds; then applying $g_C(t) = g^*(v(t))$ along the common trajectory keeps
$v_1 = v_2$ and carries both neurons together to threshold. At $v^* = 0$ the formula gives $g^* = 0$
and the origin is an equilibrium, so a pair at rest needs a pre-pulse to leave it.

## Expansion

Pairwise conditions extend to large ensembles: a common input can select which subensemble fires, with heterogeneity of
$(\alpha_k, \beta_k)$ acting as the resource that underactuated control exploits.

## Sources

- S. Ching, J. T. Ritt, "Control strategies for underactuated neural ensembles driven by optogenetic
  stimulation", Frontiers in Neural Circuits 7 (2013) 54, Section 2.3, Eq. (7), <https://doi.org/10.3389/fncir.2013.00054> (PMC3620532).
