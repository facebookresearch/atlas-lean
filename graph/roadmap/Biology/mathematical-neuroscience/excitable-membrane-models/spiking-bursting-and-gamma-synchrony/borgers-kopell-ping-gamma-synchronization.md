# Börgers–Kopell PING gamma rhythm synchronization

This node covers the analysis of Pyramidal–Interneuronal Network Gamma (PING) rhythms in coupled excitatory–inhibitory (E–I) spiking networks by C. Börgers and N. Kopell (2003, 2005). Consider a population of theta (quadratic integrate-and-fire) or Hodgkin–Huxley-type excitatory (E) neurons receiving tonic drive $I_E$, reciprocally coupled to inhibitory (I) interneurons with synaptic GABA$_A$ decay time constant $\tau_I$ and drive $I_I$. In a PING rhythm an E-cell volley triggers an I-cell volley that silences the E cells for a time set mainly by $\tau_I$, which sets the gamma period. Börgers and Kopell analyse when this rhythm is synchronous and how it breaks down, by numerical simulation combined with heuristic arguments and calculations for idealized reduced models.

1. *Synchrony* (2003): when $I_I$ is low enough that the I cells fire only when recruited by E cells, the E cells synchronize the I cells and vice versa. Under ideal conditions (homogeneous parameters, all-to-all connectivity) this mechanism can give perfect synchrony; with sparse, random connectivity, approximate synchrony persists as long as the variance of the number of synaptic inputs per cell is small enough. Strengthening the E-to-I synapses reduces the desynchronizing effect of random connectivity, strengthening the I-to-E synapses does not, and faster decay of inhibition gives tighter synchrony.
2. *Breakdown* (2005): the rhythm is lost when the drive $I_I$ to the I cells becomes too large, in at least two ways: *phase walkthrough*, in which the I cells spike in synchrony but ahead of the E cells, without being prompted by them; and loss of I-cell synchrony, whose activity *suppresses* the E cells. Noisy E-cell spiking can lead to phase walkthrough, and noisy I-cell spiking to suppression. Their analysis of these conditions indicates that PING rhythms far below the gamma range are robust to noise only for carefully tuned parameters, and they argue that heterogeneity defeats the mechanism far above the gamma range.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the canonical E–I theta-neuron PING network with synaptic gating variables $s_E, s_I$ and decay time $\tau_I$.
2. Spike-time analysis of an idealized E–I theta-neuron network in which each E volley triggers an instantaneous I volley, giving the period as a function of $\tau_I$ and $I_E$ and the synchronizing effect of strong inhibition.
3. The breakdown mechanisms (phase walkthrough and suppression) under large or noisy drive (Börgers and Kopell, 2005), separating what is proved for reduced models from what is observed numerically.

## Sources

- C. Börgers and N. Kopell, "Synchronization in networks of excitatory and inhibitory neurons with sparse, random connectivity", *Neural Computation* 15 (2003), 509–538.
- C. Börgers and N. Kopell, "Effects of noisy drive on rhythms in networks of excitatory and inhibitory neurons", *Neural Computation* 17 (2005), 557–608.
