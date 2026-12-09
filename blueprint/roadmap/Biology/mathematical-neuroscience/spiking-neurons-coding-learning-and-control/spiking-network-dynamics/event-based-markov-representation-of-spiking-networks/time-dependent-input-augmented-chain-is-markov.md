# Time-dependent input: augmented chain is Markov

This page considers inhibitory networks of noisy perfect integrate-and-fire neurons whose external input or threshold varies in time. It asks what state the countdown description needs, beyond the countdowns themselves, to evolve on its own from one spike time to the next.

**Perfect integrate-and-fire network.** Each neuron $i = 1, \dots, N$ has membrane potential $V^{(i)}$, which obeys $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$ between spikes. Here $\tau_i > 0$ is a time constant, $I_e^{(i)}(t)$ is the external input current, $\sigma_i > 0$ is the noise intensity, and $W^{(1)}, \dots, W^{(N)}$ are independent standard Brownian motions. Neuron $i$ fires when $V^{(i)}$ reaches the threshold $\theta(t)$. Its potential is then reset to $V_r^{(i)}$, and every neuron $j$ receiving the spike jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$, where $w_{ij}$ is the synaptic weight from $i$ to $j$. The network is *inhibitory* when every $w_{ij} \le 0$.

**Countdown process.** Let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The *countdown sequence* $(X_n, t_n)$ records the countdowns $X_n = X(t_n^+)$ just after the $n$-th spike time $t_n$. The *countdown hypotheses* require that the law of $Y_0$, the laws of the reset variables $Y^{(i)}$, and the laws of the interaction variables $\eta_{ij}$ conditional on the last countdown value are known and depend only on the state at the spike time.

**Proposition.** Consider an inhibitory network of perfect integrate-and-fire neurons with time-dependent input $I_e^{(i)}(t)$ or threshold $\theta(t)$. Its reset and interaction laws also depend on the spike time, through first-passage times of Brownian motion to explicit moving boundaries, and the countdown hypotheses hold once the last spike time $t_n$ is adjoined to the state: with time-dependent input or threshold, $(X_n, t_n)$ (with $t_n$ the last spike time) is an autonomous Markov chain.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Proposition 2.1 (Section 2.2.1), <https://doi.org/10.48550/arXiv.0911.3462>.
