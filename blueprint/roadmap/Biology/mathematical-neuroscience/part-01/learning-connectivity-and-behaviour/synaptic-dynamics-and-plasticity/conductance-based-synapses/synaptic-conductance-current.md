# Conductance-based synaptic current and effective membrane time constant

A conductance-based synapse injects current proportional to both a nonnegative time-varying synaptic conductance and the driving force relative to a reversal potential, simultaneously shortening the effective membrane time constant.

**Definition.** Consider a single-compartment membrane with capacitance $C_m > 0$, leak conductance $g_L > 0$, leak reversal potential $E_L \in \mathbb{R}$, and $M \ge 1$ synaptic channels with nonnegative conductances $g_k(t) \ge 0$ and reversal potentials $E_k \in \mathbb{R}$. The *conductance-based synaptic current* of channel $k$ at membrane voltage $V(t)$ is

$$
I_{\mathrm{syn},k}(t) = g_k(t)\bigl(V(t) - E_k\bigr),
$$

with outward-positive sign convention, so that the subthreshold membrane equation with applied current $I_{\mathrm{app}}(t)$ reads

$$
C_m \frac{dV}{dt} = -g_L(V - E_L) - \sum_{k=1}^M g_k(t)(V - E_k) + I_{\mathrm{app}}(t).
$$

Writing $V_{\mathrm{rest}} = E_L$ for the passive resting potential, a synapse is *excitatory* if $E_k > V_{\mathrm{rest}}$, *hyperpolarizing inhibitory* if $E_k < V_{\mathrm{rest}}$, and *shunting inhibitory* if $E_k = V_{\mathrm{rest}}$. Because $g_L + \sum_{k=1}^M g_k(t) \ge g_L > 0$, the total conductance is strictly positive and defines the instantaneous *effective membrane time constant*

$$
\tau_{\mathrm{eff}}(t) = \frac{C_m}{g_L + \sum_{k=1}^M g_k(t)} \le \frac{C_m}{g_L} = \tau_m.
$$

**Boundary cases.** When every $g_k(t) = 0$, the equation reduces to the passive RC membrane with time constant $\tau_m = C_m / g_L$. Unlike current-based synapses, when $I_{\mathrm{app}} = 0$ the driving force $V - E_k$ reverses sign across $E_k$, making the closed reversal-potential interval $[\min(E_L, E_1, \dots, E_M), \max(E_L, E_1, \dots, E_M)]$ forward invariant for any nonnegative conductances $g_k(t) \ge 0$.

## Depends on

- [Membrane time constant](../../../../nernst-potential-and-the-steady-state-cable-equa/time-constant.md)
- [Hodgkin–Huxley membrane parameters](../../../../hodgkin-huxley-model/params.md)

## Proof depends on

None.

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8 (Synapses), Eqs. (5.33)–(5.35). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 3, §3.1. <https://doi.org/10.1017/CBO9781107447615>
