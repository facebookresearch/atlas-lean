# Gerstner-van Hemmen-Cowan locking theorem for spiking neurons

In a homogeneous network of spike-response neurons, a coherent oscillation exists for suitable coupling and is asymptotically stable exactly when the summed postsynaptic potential is rising at the moment the threshold is crossed: the locking theorem.

Let each neuron have potential $h_i(t) = \eta(t - \hat t_i) + \frac{J_0}{N} \sum_{j} \sum_{f} \epsilon(t - t_j^f - \Delta)$, where $\hat t_i$ is its last spike, $\eta \le 0$ a refractory kernel, $\epsilon \ge 0$ a smooth postsynaptic kernel, $J_0 \in \mathbb{R}$, $\Delta \ge 0$ a delay, and let neuron $i$ fire when $h_i$ reaches the threshold $\vartheta$ from below. Suppose a coherent solution exists in which all neurons fire at times $kT$, $k \in \mathbb{Z}$, with $T > 0$.

**Theorem (Gerstner, van Hemmen and Cowan, 1996).** Under the hypotheses above, small perturbations of the firing times evolve by a linear recursion whose coefficients are $\epsilon'(kT - \Delta)$ weighted by the slope at threshold, and the coherent state is asymptotically stable if and only if

$$
\frac{d}{dt} \Big( \sum_{k \ge 1} J_0\, \epsilon(kT - \Delta + t) \Big) \Big|_{t = 0} > 0 ,
$$

that is, the threshold is crossed while the summed postsynaptic potential is increasing; this criterion holds for any coupling strength, not only weak coupling, and explains why excitation with delays or inhibition with slow synapses can lock.

## Depends on

None.

## Proof depends on

- [Mirollo–Strogatz synchronization of pulse-coupled oscillators](../../coupled-oscillators/ae-eventually-synchronized.md)
- [Linear stability criterion for in-phase and anti-phase locking of two neural oscillators](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/two-neuron-phase-locking-stability-criterion.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spike response model and the self-consistency condition for the coherent state.
2. Linearization of the firing-time map about perfect synchrony.
3. Locking theorem: stability iff the summed postsynaptic potential has positive slope at threshold.

## Sources

- [W. Gerstner, J. L. van Hemmen and J. D. Cowan, *What matters in neuronal locking?*, Neural Comput. 8 (1996), 1653-1676](https://doi.org/10.1162/neco.1996.8.8.1653)
