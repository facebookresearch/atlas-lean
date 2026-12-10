# Spiking network ergodicity under periodic input

This page concerns a stochastic spiking network driven by input neurons whose Poisson rates vary periodically in time, as under a background brain rhythm. It asks how the distribution of network states, observed at one fixed phase of the input cycle, behaves over many cycles from an arbitrary initial state.

**Setting.** Consider a network of $n$ spiking neurons with arbitrary internal structure (multi-compartment neurons, nonlinear dendrites, heterogeneous synapses with short-term dynamics) whose firing is stochastic, driven by input neurons that fire as Poisson processes with rate vector $\mathbf r$. Define the network's Markov state $\mathbf z$ at time $t$ as the record of all spikes in the window $(t - \tau, t]$ (for a window $\tau$ at least as long as any memory in the neuron and synapse models), together with any internal variables needed to make the evolution Markov. The resting state $\mathbf 0$ is the state with no spikes in the window. Let $\rho_i(t)$ be the instantaneous firing rate of neuron $i$ at time $t$. Assume the network is *sufficiently stochastic*: counting the input neurons as part of the circuit, as the source does, the summed instantaneous firing rate of all network and input neurons is bounded, $\sum_i \rho_i(t) \le R < \infty$, at every time, for every state and every admissible input (so the input rates are bounded too). Write $\varepsilon = e^{-R\tau}$.

The inputs are *periodic with period* $T_0 > 0$ when $\mathbf r(t + T_0) = \mathbf r(t)$ for all $t$ (some components may be constant). A *phase* is a number $\phi$ with $0 \le \phi < T_0$, and the distribution of network states at phase $\phi$ is the distribution of $\mathbf z$ at the times $\phi, \phi + T_0, \phi + 2T_0, \dots$. A *phase-specific stationary distribution* $p_\phi(\mathbf z)$ is a distribution of network states at phase $\phi$ that is reproduced after each full period. Distances between distributions are measured in total variation, $\| \mu - \nu \|_{TV}$.

**Theorem.** With inputs that are periodic with period $T_0$, the distribution of network states at each fixed phase of the input converges exponentially fast to a unique phase-specific stationary distribution $p_\phi(\mathbf z)$.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Expansion

The Doeblin minorization comes from the rate bound: the probability that a point process with total intensity at most $R$ produces no event in an interval of length $\tau$ is at least $e^{-R\tau}$, and an empty spike window is the resting state. Write $\mu - \nu = (\mu-\nu)^+ - (\mu-\nu)^-$; both parts have the same total mass, and after one window each part has placed at least the fraction $\varepsilon$ of its mass on the resting state, so these common parts cancel and the remaining mass is at most $(1-\varepsilon)$ times the original. A deterministic network violates the rate bound (an input that forces firing with probability one corresponds to an infinite rate) and is outside the theorem.

## Sources

- S. Habenschuss, Z. Jonke, W. Maass, "Stochastic computations in cortical microcircuit models", PLoS Computational Biology (2013), Results, Theorem 2; Methods, Lemma 4 (periodic inputs). <https://doi.org/10.1371/journal.pcbi.1003311> (PMC3828141).
