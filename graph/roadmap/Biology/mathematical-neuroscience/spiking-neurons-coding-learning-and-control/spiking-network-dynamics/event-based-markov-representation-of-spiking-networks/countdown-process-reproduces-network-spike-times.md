# Countdown process reproduces network spike times

This page asks when the spike times of a network of noisy spiking neurons can be generated without simulating the membrane potentials, using a countdown process that tracks, for each neuron, the time left before its next spike.

**Network.** A network of $N$ spiking neurons has state $V_t$ (membrane potentials $V^{(i)}(t)$ and possibly other variables) and starts from $V_0$. Neuron $i$ fires a spike when $V^{(i)}$ reaches its threshold $\theta(t)$. Its potential is then reset to $V_r^{(i)}$, and the state of every neuron receiving the spike is modified. The spike times of the network are the times at which some neuron fires.

**Countdown process.** In a network of $N$ spiking neurons, let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$, whose law depends only on the current countdown value $X^{(j)}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The spike times of the countdown process are the times $t_1 < t_2 < \dots$ at which some countdown reaches $0$. The embedded *countdown sequence* $(X_n, t_n)$ records the countdowns $X_n = X(t_n^+)$ just after the $n$-th spike time $t_n$.

**Theorem.** Let a network of $N$ spiking neurons with state $V_t$ (membrane potentials and possibly other variables) start from $V_0$, and suppose that the law of $Y_0$, the laws of the one-dimensional reset variables $Y^{(i)}$, and the laws of the one-dimensional interaction variables $\eta_{ij}$ conditional on the last countdown value are known and depend only on the countdown state at the spike time. Then the law of the spike times of the network equals the law of the spike times of the countdown process (equivalently, of the countdown sequence) with these ingredients.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process, Theorem 1.2), <https://doi.org/10.48550/arXiv.0911.3462>.
