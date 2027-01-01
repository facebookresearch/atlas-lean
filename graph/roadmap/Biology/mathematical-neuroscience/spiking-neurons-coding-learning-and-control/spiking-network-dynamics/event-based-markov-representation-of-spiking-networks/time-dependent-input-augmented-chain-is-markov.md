# Time-dependent input: augmented chain is Markov

This page considers networks of stochastic spiking neurons whose external input or threshold varies in time. It asks what state the countdown description needs, beyond the countdowns themselves, to evolve on its own from one spike time to the next.

**Countdown process.** In a network of $N$ spiking neurons, let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state with no input);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$, whose law depends on the current countdown value $X^{(j)}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The *countdown sequence* $(X_n, t_n)$ records the countdowns at successive spike times $t_n$.

**Perfect integrate-and-fire network.** Each neuron $i$ obeys $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$, with jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$, $w_{ij} \le 0$, at incoming spikes. The input current $I_e^{(i)}(t)$ and/or the threshold depend on time, so the reset and interaction random variables depend on the last spike time, through first-passage times of Brownian motion to explicit moving boundaries.

**Proposition.** For this network, the chain $(X_n, t_n)$, with $t_n$ the last spike time, is an autonomous Markov chain.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process), Section 2.2.1 (perfect integrate-and-fire neurons, Proposition 2.1), <https://doi.org/10.48550/arXiv.0911.3462>.
