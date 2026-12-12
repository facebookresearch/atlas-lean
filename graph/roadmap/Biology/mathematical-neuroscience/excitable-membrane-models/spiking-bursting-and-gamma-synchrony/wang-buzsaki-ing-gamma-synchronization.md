# Wang–Buzsáki ING interneuronal gamma synchronization theorem

This node covers the Interneuronal Network Gamma (ING) synchronization theorem of X.-J. Wang and G. Buzsáki (1996) and its phase-response analysis (van Vreeswijk, Abbott, and Ermentrout, 1994; White, Chow, Ritt, Soto-Treviño, and Kopell, 1998) for mutually coupled purely inhibitory GABAergic interneuron networks. Contrary to the intuition that mutual inhibition always induces anti-phase alternation, mutually inhibitory conductance-based interneurons synchronize stably in-phase at gamma frequency (~40 Hz) provided the inhibitory synaptic decay time constant $\tau_{\mathrm{syn}}$ is slow relative to the action-potential duration yet commensurate with the interspike interval:

1. For homogeneous networks, the synchronous in-phase state is asymptotically stable iff the inhibitory synaptic decay time $\tau_{\mathrm{syn}}$ lies above the critical threshold determined by the sign of the odd part of the phase-interaction function $H'_{\mathrm{odd}}(0) > 0$.
2. In the presence of intrinsic drive heterogeneity (spread $\Delta I / I$), ING coherence persists only below a strict heterogeneity threshold (of order $\sim 10\%$ in the Wang–Buzsáki conductance model), beyond which the network loses synchrony into asynchronous firing or cluster suppression.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weakly-coupled phase-reduction analysis of two mutually inhibitory spiking oscillators (van Vreeswijk–Abbott–Ermentrout) proving the critical synaptic decay threshold $\tau_{\mathrm{syn}} > \tau_c$ at which in-phase synchrony replaces anti-phase firing.
2. Formulation of the Wang–Buzsáki fast-spiking interneuron conductance network with GABA$_A$ synapses.
3. Derivation of the coherence frequency window (30–80 Hz) and the heterogeneity-induced desynchronization / suppression boundary (Wang and Buzsáki, 1996; White et al., 1998).

## Sources

- X.-J. Wang and G. Buzsáki, "Gamma oscillation by synaptic inhibition in a hippocampal interneuronal network model", *Journal of Neuroscience* 16 (1996), 6402–6413.
- C. van Vreeswijk, L. F. Abbott, and G. B. Ermentrout, "When inhibition not excitation synchronizes neural firing", *Journal of Computational Neuroscience* 1 (1994), 313–321.
