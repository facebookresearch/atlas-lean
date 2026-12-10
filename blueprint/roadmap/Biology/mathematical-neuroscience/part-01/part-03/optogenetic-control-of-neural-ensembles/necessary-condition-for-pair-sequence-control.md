# Necessary condition for pair sequence control

This page asks which pairs of leaky integrate-and-fire neurons, driven by one common nonnegative light-gated conductance, can be made to fire in every order. It gives a condition on the leak rates and light sensitivities that any such pair must meet.

**Model.** An uncoupled ensemble of leaky integrate-and-fire neurons is driven by one common,
nonnegative light-gated conductance $g_C(t) \ge 0$:

$$\frac{dv_k}{dt} = -\alpha_k v_k + g_C(t)\, \beta_k (E - v_k), \qquad k = 1, \dots, N,$$

where $v_k$ is the membrane potential of neuron $k$, $\alpha_k > 0$ is the leak rate, $\beta_k > 0$ the neuron's sensitivity to the light, and the
channel reversal potential $E$ exceeds the spike threshold $v_T$; when $v_k$ reaches $v_T$ the neuron
spikes and resets to $0$. Here $N = 2$. The pair is heterogeneous if $\alpha_1 \ne \alpha_2$ and $\beta_1 \ne \beta_2$.

**Controllability notions.** A spike sequence is a list of neuron labels $(s_1, \dots, s_M)$ in firing
order, without timing. The ensemble is sequence controllable if every sequence can be produced by some admissible input $g_C(t) \ge 0$ from any initial condition.

**Proposition.** For a heterogeneous pair labelled so that $\alpha_1 > \alpha_2$,
sequence controllability requires

$$\frac{\alpha_1 - \alpha_2}{\beta_1 - \beta_2} > 0, \qquad\text{that is,}\qquad \beta_1 > \beta_2 .$$

## Expansion

If $\beta_1 < \beta_2$ while $\alpha_1 > \alpha_2$, then at any common
voltage $v^*$ one has $\dot v_1 < \dot v_2$ (with $\dot v_k = dv_k/dt$) for every $g_C \ge 0$, so neuron 1 can never overtake
neuron 2 from below, and no sequence in which neuron 1 fires twice without neuron 2 firing in between
is reachable. For a randomly drawn pair from a generic heterogeneous ensemble this fails with
probability about one half, so common input severely limits control.

## Sources

- S. Ching, J. T. Ritt, "Control strategies for underactuated neural ensembles driven by optogenetic
  stimulation", Frontiers in Neural Circuits 7 (2013) 54, Section 2.3, Proposition 1 with Eq. (2), <https://doi.org/10.3389/fncir.2013.00054> (PMC3620532).
