# Knight population encoding by uncoupled integrate-and-fire neurons

A large population of identical uncoupled perfect integrate-and-fire neurons with uniformly spread phases transmits any time-varying input instantaneously: its population firing rate is proportional to the input at every moment.

Let $N \to \infty$ identical neurons obey $\dot v_i = s(t)$ with threshold $\theta > 0$ and reset to $0$, where $s$ is a continuous positive input, and suppose the initial potentials are distributed with uniform density on $[0, \theta)$. Let $r(t)$ be the population rate, the number of spikes per unit time divided by $N$ in the limit.

**Theorem (Knight, 1972).** Under the hypotheses above, the uniform density is invariant under the flow and the population rate equals

$$
r(t) = \frac{s(t)}{\theta} \qquad \text{for all } t \ge 0 ,
$$

for every positive continuous input; for leaky integrate-and-fire neurons the linear response of the population rate to small input modulations has an explicit transfer function with resonances at multiples of the mean firing rate, which are smoothed when noise is added.

## Depends on

None.

## Proof depends on

- [Period of the leaky integrate-and-fire neuron](../../leaky-integrate-and-fire-neuron/lif-period.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-density equation for an uncoupled oscillator population and invariance of the uniform density.
2. Exact instantaneous encoding for the perfect integrator.
3. Linear transfer function for leaky neurons and its resonances.

## Sources

- [B. W. Knight, *Dynamics of encoding in a population of neurons*, J. Gen. Physiol. 59 (1972), 734-766](https://doi.org/10.1085/jgp.59.6.734)
