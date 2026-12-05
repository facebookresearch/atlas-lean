# Pair-based spike-timing-dependent plasticity (STDP) learning window

Pair-based STDP modifies each synaptic weight as a sum over pre- and postsynaptic spike pairs weighted by an asymmetric temporal kernel that potentiates causal pre-before-post pairs and depresses anticausal post-before-pre pairs.

**Definition.** Fix positive potentiation and depression amplitudes $A_+ > 0, A_- > 0$, positive time constants $\tau_+ > 0, \tau_- > 0$, and a synaptic weight cap $w_{\max} > 0$. The *asymmetric exponential pair-based STDP learning window* $W : \mathbb{R} \setminus \{0\} \to \mathbb{R}$ is defined as a function of the spike-time difference $\Delta t = t_{\mathrm{post}} - t_{\mathrm{pre}}$ by

$$
W(\Delta t) = \begin{cases} A_+\, e^{-\Delta t / \tau_+}, & \Delta t > 0, \\ -A_-\, e^{\Delta t / \tau_-}, & \Delta t < 0, \end{cases}
$$

with $W(0) = 0$ by convention. Its total integral is

$$
\bar{W} = \int_{-\infty}^{\infty} W(s)\, ds = A_+ \tau_+ - A_- \tau_-.
$$

Given finite presynaptic spike times $\{t_j^{(m)}\}$ at synapse $j$ and postsynaptic spike times $\{t_{\mathrm{post}}^{(k)}\}$, the *all-to-all additive pair-based STDP update* increments $w_j$ by $\sum_{k,m} W\bigl(t_{\mathrm{post}}^{(k)} - t_j^{(m)}\bigr)$, clipped at each update to the hard-bound interval $[0, w_{\max}]$.

**Scope.** Nearest-neighbor pairing schemes restrict the double sum to adjacent pre–post pairs; in the low-rate limit $\nu \tau_\pm \ll 1$, all-to-all and nearest-neighbor rules coincide to leading order.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Conductance-based synaptic current and effective membrane time constant](../conductance-based-synapses/synaptic-conductance-current.md)

## Sources

- S. Song, K. D. Miller, and L. F. Abbott, "Competitive Hebbian learning through spike-timing-dependent synaptic plasticity," *Nature Neuroscience* 3(9) (2000), 919–926. <https://doi.org/10.1038/78829>
- R. Kempter, W. Gerstner, and J. L. van Hemmen, "Hebbian learning and spiking neurons," *Physical Review E* 59(4) (1999), 4498–4514, Eqs. (1)–(6). <https://doi.org/10.1103/PhysRevE.59.4498>
