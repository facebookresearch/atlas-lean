# Countdown laws for inhibitory PIF networks

This page applies the countdown description of stochastic spiking networks to inhibitory networks of noisy perfect integrate-and-fire (PIF) neurons with constant input and threshold. It asks what the reset and interaction random variables of these networks are.

**Perfect integrate-and-fire network.** Each neuron $i = 1, \dots, N$ has membrane potential $V^{(i)}$, which obeys $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$ between spikes. Here $\tau_i > 0$ is a time constant, $I_e^{(i)}$ is the external input current, $\sigma_i > 0$ is the noise intensity, and $W^{(1)}, \dots, W^{(N)}$ are independent standard Brownian motions. Neuron $i$ fires when $V^{(i)}$ reaches the threshold $\theta$. Its potential is then reset to $V_r^{(i)}$, and every neuron $j$ receiving the spike jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$, where $w_{ij}$ is the synaptic weight from $i$ to $j$. The network is *inhibitory* when every $w_{ij} \le 0$.

**Countdown process.** Let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The *countdown hypotheses* require that the law of $Y_0$, the laws of the one-dimensional reset variables $Y^{(i)}$, and the laws of the one-dimensional interaction variables $\eta_{ij}$ conditional on the last countdown value are known and depend only on the countdown state at the spike time. A *linear boundary* is a level of the form $t \mapsto a + bt$. Here a *drifted Brownian motion* is a Brownian motion with noise intensity $\sigma_i$ plus a constant drift set by the constant input, started at $0$.

**Theorem.** Consider the countdown hypotheses above. Then inhibitory networks of perfect integrate-and-fire neurons $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$, with jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$ at incoming spikes, with constant input $I_e^{(i)}$ (and constant threshold) satisfy these hypotheses, with reset and interaction variables given by first-passage times of Brownian motion to linear boundaries (the interaction variable adds to $X^{(j)}$ the first-passage time of a drifted Brownian motion to the level $|w_{ij}|$).

## Proof sketch

Spikes are the only events that couple neurons, so between them each neuron evolves independently, and the time at which it would cross threshold summarizes its future. When a neuron with countdown $X^{(j)}$ receives an inhibitory jump $w_{ij} < 0$, it can't fire before $X^{(j)}$. By the strong Markov property of the noise, the extra delay after $X^{(j)}$ is a fresh first-passage time, independent of the past given $X^{(j)}$.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 2.2.1, <https://doi.org/10.48550/arXiv.0911.3462>.
