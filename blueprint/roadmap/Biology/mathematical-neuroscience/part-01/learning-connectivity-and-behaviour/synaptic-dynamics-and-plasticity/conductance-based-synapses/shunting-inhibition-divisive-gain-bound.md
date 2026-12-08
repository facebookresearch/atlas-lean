# Divisive subthreshold gain control by shunting inhibition

In a single-compartment conductance-based neuron at steady state, tonic shunting inhibition whose reversal potential equals the leak potential divides the subthreshold depolarization produced by an excitatory conductance without shifting the resting voltage.

**Theorem.** Consider the single-compartment conductance-based membrane with leak conductance $g_L > 0$, leak reversal potential $E_L$, tonic excitatory conductance $g_E \ge 0$ with $E_E > E_L$, and tonic shunting inhibitory conductance $g_I \ge 0$ with $E_I = E_L$ (and $I_{\mathrm{app}} = 0$). Then the unique steady-state membrane potential $V_\infty$ satisfies

$$
V_\infty - E_L = \frac{g_E (E_E - E_L)}{g_L + g_E + g_I}.
$$

In particular:

1. At zero excitation ($g_E = 0$), $V_\infty = E_L$ independently of $g_I$ (silent inhibition).
2. In the small-excitation regime $g_E \ll g_L + g_I$, the depolarization satisfies $V_\infty - E_L = \frac{E_E - E_L}{g_L + g_I}\, g_E + O(g_E^2)$, so increasing $g_I$ scales the subthreshold gain divisively by the factor $(g_L + g_I)^{-1}$.
3. For every $g_E > 0$, $V_\infty$ is strictly decreasing in $g_I \ge 0$ and satisfies $0 < V_\infty - E_L < E_E - E_L$.

**Derivation.** Setting $dV/dt = 0$ in $-g_L(V - E_L) - g_E(V - E_E) - g_I(V - E_L) = 0$ and writing $V - E_E = (V - E_L) - (E_E - E_L)$ yields $(g_L + g_E + g_I)(V_\infty - E_L) = g_E(E_E - E_L)$. Because $g_L + g_E + g_I \ge g_L > 0$, the denominator never vanishes, giving the stated identity and strict monotonicity. Holt and Koch (1997) emphasize that above firing threshold, when the time-averaged voltage is clamped near a reset-to-threshold mean $\bar{V} > E_L$, the same conductance term $g_I(\bar{V} - E_L)$ acts predominantly as a subtractive outward current on the f–I curve rather than a purely divisive factor.

## Depends on

- [Membrane Field](membrane-field.md)
- [Shunting Inhibitory](shunting-inhibitory.md)
- [Total Conductance](total-conductance.md)

## Proof depends on

- [Conductance-based synapses: total conductance, time-constant bound and reversal-interval invariance](synaptic-conductance-current.md)

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- G. R. Holt and C. Koch, "Shunting inhibition does not have a divisive effect on firing rates," *Neural Computation* 9(5) (1997), 1001–1013. <https://doi.org/10.1162/neco.1997.9.5.1001>
