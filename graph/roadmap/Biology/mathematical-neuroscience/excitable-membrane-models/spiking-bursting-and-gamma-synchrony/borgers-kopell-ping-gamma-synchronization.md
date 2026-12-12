# Börgers–Kopell PING gamma rhythm synchronization theorem

This node covers the synchronization and breakdown theorems of C. Börgers and N. Kopell (2003, 2005) for Pyramidal–Interneuronal Network Gamma (PING) rhythms in coupled excitatory–inhibitory (E–I) spiking neural networks. Consider a population of theta (quadratic integrate-and-fire) or Hodgkin–Huxley excitatory (E) neurons receiving tonic drive $I_E$ reciprocally coupled to inhibitory (I) interneurons with synaptic GABA$_A$ decay time constant $\tau_I$ and drive $I_I$. Börgers and Kopell proved rigorous existence, stability, and breakdown conditions for coherent PING gamma oscillations (in which an E-cell volley triggers an I-cell volley that silences the E cells for a duration $\propto \tau_I$, setting the gamma period):

1. When $I_I$ is below the autonomous I-cell firing threshold (so I cells fire only when recruited by E cells) and E-to-I and I-to-E coupling strengths are sufficiently strong, synchronous PING rhythms exist and are globally/locally asymptotically stable even under moderate drive heterogeneity.
2. When E-cell drive heterogeneity exceeds a sharp threshold, synchrony breaks down via *suppression* of less-driven E cells; when I-cell tonic drive $I_I$ is too high, PING breaks down via *phase walk-through* as autonomous I-cell spikes decouple from E volleys.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the canonical E–I theta-neuron PING network with synaptic gating variables $s_E, s_I$ and decay time $\tau_I$.
2. Exact Poincaré spike-time map analysis for a single E–I pair and homogeneous E–I network proving existence and asymptotic stability of the PING rhythm and deriving its oscillation period as a function of $\tau_I$ and $I_E$.
3. Analysis of heterogeneous drives establishing the exact suppression and phase walk-through breakdown boundaries (Börgers and Kopell, 2005).

## Sources

- C. Börgers and N. Kopell, "Synchronization in networks of excitatory and inhibitory neurons with sparse, random connectivity", *Neural Computation* 15 (2003), 509–538.
- C. Börgers and N. Kopell, "Effects of noisy drive on rhythms in networks of excitatory and inhibitory neurons", *Neural Computation* 17 (2005), 557–608.
