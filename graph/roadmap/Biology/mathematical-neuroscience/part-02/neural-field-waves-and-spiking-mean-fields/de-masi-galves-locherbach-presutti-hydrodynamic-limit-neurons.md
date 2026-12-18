# De Masi-Galves-Locherbach-Presutti hydrodynamic limit for interacting neurons

For neurons interacting through both chemical and electrical synapses, with potentials attracted to the population mean, reset to zero at spikes and kicked by other neurons' spikes, the empirical distribution of potentials converges as the population grows to the solution of a nonlinear transport equation.

Let $N$ neurons have potentials $U_i(t) \ge 0$ that, between spikes, obey $\dot U_i = -\lambda(U_i - \bar U_N)$ with $\lambda > 0$ and $\bar U_N = N^{-1}\sum_j U_j$ (electrical synapses); neuron $i$ spikes at rate $\varphi(U_i)$, after which $U_i$ is reset to $0$ and every other $U_j$ increases by $1/N$ (chemical synapses). Assume $\varphi : [0, \infty) \to [0, \infty)$ is nondecreasing and Lipschitz continuous, and the initial potentials are i.i.d. with a compactly supported density $\rho_0$.

**Theorem (De Masi, Galves, Locherbach and Presutti, 2015).** Under the hypotheses above, for every $T > 0$ the empirical measures $N^{-1}\sum_i \delta_{U_i(t)}$ converge, uniformly for $t \in [0, T]$ in probability, to $\rho(t, u)\, du$, where $\rho$ is the solution of

$$
\partial_t \rho + \partial_u\Big[\big(p(t) - \lambda(u - \bar u(t))\big)\rho\Big] = -\varphi(u)\rho + p(t)\, \delta_0(u), \qquad p(t) = \int \varphi\, \rho(t, \cdot), \quad \bar u(t) = \int u\, \rho(t, u)\, du ,
$$

with $\rho(0, \cdot) = \rho_0$; here $p(t)$ is the limiting firing rate, which drives the potentials upward through the chemical kicks, and the electrical coupling attracts them to the mean $\bar u(t)$. The proof couples the particle system with an auxiliary process and gives explicit error bounds.

## Depends on

None.

## Proof depends on

- [Propagation of chaos in Hodgkin–Huxley and FitzHugh–Nagumo networks](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/mean-field-limits-of-multipopulation-neural-networks/propagation-of-chaos-in-hodgkin-huxley-and-fitzhugh-nagumo-networks.md)
- [Exponential interarrivals give a Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process-count.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Piecewise-deterministic Markov model with electrical mean coupling, reset and chemical kicks.
2. Coupling with an auxiliary process and estimates on the empirical measure.
3. Identification of the limit with the nonlinear transport equation and its well-posedness.

## Sources

- [A. De Masi, A. Galves, E. Locherbach and E. Presutti, *Hydrodynamic limit for interacting neurons*, J. Stat. Phys. 158 (2015), 866-902](https://doi.org/10.1007/s10955-014-1145-1)
