# Wang–Buzsáki ING interneuronal gamma synchronization

This node covers interneuronal network gamma (ING) synchronization: the computer simulations of X.-J. Wang and G. Buzsáki (1996), the phase-reduction analysis of C. van Vreeswijk, L. F. Abbott, and G. B. Ermentrout (1994), and the study of heterogeneous inhibitory networks by J. A. White, C. C. Chow, J. Ritt, C. Soto-Treviño, and N. Kopell (1998). Contrary to the intuition that mutual inhibition always produces anti-phase alternation, mutually inhibitory interneurons can fire in phase:

1. *Phase-reduction criterion* (van Vreeswijk, Abbott, and Ermentrout, 1994): for two identical weakly coupled neurons with noninstantaneous synapses, reduced to their phase dynamics, inhibition rather than excitation makes the in-phase state stable when the rise time of the synapse is longer than the duration of an action potential. For leaky integrate-and-fire oscillators with alpha-function synapses, the in-phase state of the phase-reduced dynamics is asymptotically stable under inhibitory coupling and unstable under excitatory coupling, for every synaptic rate.
2. *Network simulations* (Wang and Buzsáki, 1996): in computer simulations of a sparse random network of GABAergic fast-spiking interneurons, population synchrony required (i) a spike afterhyperpolarization above the GABA$_A$ reversal potential, (ii) a sufficiently large ratio of synaptic decay time to oscillation period, (iii) modest heterogeneity, made possible by the steep frequency–current relation of fast-spiking cells, and (iv) a critical minimal average number of synaptic contacts per cell, insensitive to network size. As the GABA$_A$ conductance, the synaptic decay time, or the drive varied, firing frequencies changed monotonically, but synchrony was high only in the gamma band (20–80 Hz). White et al. (1998) found that with mild heterogeneity synchrony is never perfect and breaks down in two distinct ways, depending on the ratio of the synaptic decay time to the firing period.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weakly-coupled phase-reduction analysis of two mutually inhibitory spiking oscillators (van Vreeswijk–Abbott–Ermentrout), proving that inhibition synchronizes when the synaptic rise time exceeds the spike duration, and for every synaptic rate in the integrate-and-fire case with alpha-function synapses.
2. Formulation of the Wang–Buzsáki fast-spiking interneuron conductance network with GABA$_A$ synapses.
3. The simulation findings: the gamma coherence band (20–80 Hz) and the loss of synchrony under heterogeneity (Wang and Buzsáki, 1996; White et al., 1998), separating what is proved from what is observed numerically.

## Sources

- X.-J. Wang and G. Buzsáki, "Gamma oscillation by synaptic inhibition in a hippocampal interneuronal network model", *Journal of Neuroscience* 16 (1996), 6402–6413.
- C. van Vreeswijk, L. F. Abbott, and G. B. Ermentrout, "When inhibition not excitation synchronizes neural firing", *Journal of Computational Neuroscience* 1 (1994), 313–321.
- J. A. White, C. C. Chow, J. Ritt, C. Soto-Treviño, and N. Kopell, "Synchronization and oscillatory dynamics in heterogeneous, mutually inhibited neurons", *Journal of Computational Neuroscience* 5 (1998), 5–16.
