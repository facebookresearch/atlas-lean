# Sufficient condition for pair sequence control

This page asks when a pair of leaky integrate-and-fire neurons, driven by one common nonnegative light-gated conductance, can be made to fire in every order. It gives a condition on the leak rates and light sensitivities under which such control is possible.

**Model.** An uncoupled ensemble of leaky integrate-and-fire neurons is driven by one common,
nonnegative light-gated conductance $g_C(t) \ge 0$:

$$\frac{dv_k}{dt} = -\alpha_k v_k + g_C(t)\, \beta_k (E - v_k), \qquad k = 1, \dots, N,$$

where $v_k$ is the membrane potential of neuron $k$, $\alpha_k > 0$ is the leak rate, $\beta_k > 0$ the neuron's sensitivity to the light, and the
channel reversal potential $E$ exceeds the spike threshold $v_T$; when $v_k$ reaches $v_T$ the neuron
spikes and resets to $0$. Here $N = 2$. The pair is heterogeneous if $\alpha_1 \ne \alpha_2$ and $\beta_1 \ne \beta_2$.

**Controllability notions.** A spike sequence is a list of neuron labels $(s_1, \dots, s_M)$ in firing
order, without timing. The ensemble is sequence controllable if every sequence can be produced by some admissible input $g_C(t) \ge 0$ from any initial condition.

**Proposition.** Let a heterogeneous pair be labelled so that $\alpha_1 > \alpha_2$, and let it satisfy
$\frac{\alpha_1 - \alpha_2}{\beta_1 - \beta_2} > 0$, that is, $\beta_1 > \beta_2$.
The pair is sequence controllable if, in addition,

$$\frac{\alpha_1}{\beta_1} > \frac{\alpha_2}{\beta_2}.$$

## Expansion

For sufficiency, rescale time
by $\alpha_1$ and the input by $\beta_1/\alpha_1$; for each constant input $g$ the subthreshold
dynamics has the stable equilibrium $\bigl(gE/(1 + g),\ gE/(\hat\alpha/\hat\beta + g)\bigr)$ with
$\hat\alpha = \alpha_2/\alpha_1$, $\hat\beta = \beta_2/\beta_1$, and the condition
$\alpha_1/\beta_1 > \alpha_2/\beta_2$ ($\hat\alpha < \hat\beta$) puts this curve above the diagonal. An intermediate input then makes only
neuron 2 cross threshold, while a large input applied from rest makes neuron 1 cross first, owing to
its faster relaxation, so pulses of two amplitudes realize any order.

## Sources

- S. Ching, J. T. Ritt, "Control strategies for underactuated neural ensembles driven by optogenetic
  stimulation", Frontiers in Neural Circuits 7 (2013) 54, Section 2.3, Proposition 2 with Eq. (3), <https://doi.org/10.3389/fncir.2013.00054> (PMC3620532).
