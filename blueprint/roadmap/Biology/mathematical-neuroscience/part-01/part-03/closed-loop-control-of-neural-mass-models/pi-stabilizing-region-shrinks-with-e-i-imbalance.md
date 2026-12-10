# PI stabilizing region shrinks with E-I imbalance

This page concerns how the set of stabilizing proportional-integral (PI) gains for a linearized Jansen–Rit-type neural mass model depends on its excitatory and inhibitory synaptic gains. An imbalance of these gains (E-I imbalance: too strong excitation or too weak inhibition) models epileptic activity.

**Neural mass model.** The Jansen–Rit-type model has a pyramidal population and excitatory and inhibitory feedback interneuron populations with connectivity constants $C_1, \dots, C_4$, the average numbers of synaptic contacts between the populations. Each population converts firing rate to mean membrane potential by a linear synaptic kernel

$$h_e(t) = \frac{H_e}{\tau_e}\, t\, e^{-t/\tau_e}, \qquad h_i(t) = \frac{H_i}{\tau_i}\, t\, e^{-t/\tau_i} \qquad (t \ge 0),$$

where $H_e$ and $H_i$ are the average excitatory and inhibitory synaptic gains and $\tau_e$ and $\tau_i$ are the excitatory and inhibitory synaptic time constants. Each population converts potential to rate by the sigmoid $S(v) = 2e_0/(1 + e^{r(v_0 - v)})$, where $2e_0$ is the maximum firing rate, $v_0$ is the potential at which the rate is $e_0$, and $r$ is the steepness. Standard values are $H_e = 3.25$ mV, $H_i = 22$ mV, $\tau_e = 10.8$ ms, $\tau_i = 20$ ms, $C_1 = 135$, $C_2 = 0.8\,C_1$, $C_3 = C_4 = 0.25\,C_1$, $v_0 = 6$ mV, $e_0 = 2.5\ \mathrm{s}^{-1}$, $r = 0.56\ \mathrm{mV}^{-1}$. Epileptic activity is modelled as the high-amplitude limit cycle born when the fixed point loses stability in a Hopf bifurcation as $H_e$ increases or $H_i$ decreases. Linearizing at the fixed point gives a rational transfer function $G(s)$, in the Laplace variable $s$, from stimulation input $u$ to the output $y$ (the pyramidal potential, read as the local field potential).

**PI control.** With error $e(t) = r(t) - y(t)$, where $r(t)$ is the desired output (a reference signal, not the sigmoid steepness $r$), the stimulation is $u(t) = K_p e(t) + K_i \int_0^t e$, i.e. $C(s) = K_p + K_i/s$. Here $K_p$ is the proportional gain and $K_i$ is the integral gain. The closed loop has characteristic equation $\Delta(s) = s + (K_p s + K_i)\, G(s) = 0$. The stabilizing region is the set of $(K_p, K_i)$ for which every root of $\Delta$ has negative real part.

**Proposition.** For the PI-controlled linearized neural mass model, the stabilizing region in the $(K_p, K_i)$ plane shrinks as $H_e$ increases (hyper-excitation) or $H_i$ decreases (weak inhibition). This is a numerical observation: the source computes the region for $H_e = 5$, $7$ and $9$ mV and for $H_i = 15$, $17$ and $19$ mV, and it sees the region become smaller along each of these sequences.

## Sources

- J. Wang, E. Niebur, J. Hu, X. Li, "Suppressing epileptic activity in a neural mass model using a closed-loop proportional-integral controller", Scientific Reports 6 (2016), 27344, Results, section "Effect of excitatory and inhibitory NMM parameters on the stabilizing region of the PI controller" (Figs. 4–5), <https://doi.org/10.1038/srep27344> (PMC4895166).
