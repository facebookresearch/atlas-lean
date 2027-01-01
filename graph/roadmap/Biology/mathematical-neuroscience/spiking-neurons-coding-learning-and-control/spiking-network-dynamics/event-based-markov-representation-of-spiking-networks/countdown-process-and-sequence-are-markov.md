# Countdown process and sequence are Markov

This page asks whether the countdown description of a stochastic spiking network, which keeps only each neuron's time to its next spike, evolves without memory of the membrane potentials or of earlier spikes.

**Network.** A network of $N$ spiking neurons has state $V_t$ (membrane potentials $V^{(i)}(t)$ and possibly other variables) and starts from $V_0$. Neuron $i$ fires a spike when $V^{(i)}$ reaches its threshold $\theta(t)$. Its potential is then reset to $V_r^{(i)}$, and the state of every neuron receiving the spike is modified.

**Countdown process.** In a network of $N$ spiking neurons, let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$ be the *countdown process*. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$, whose law depends only on the current countdown value $X^{(j)}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The spike times $t_1 < t_2 < \dots$ are the times at which some countdown reaches $0$. The embedded *countdown sequence* $(X_n, t_n)$ records the countdowns $X_n = X(t_n^+)$ just after the $n$-th spike time $t_n$.

**Proposition.** Suppose that the law of $Y_0$, the laws of the one-dimensional reset variables $Y^{(i)}$, and the laws of the one-dimensional interaction variables $\eta_{ij}$ conditional on the last countdown value are known and depend only on the countdown state at the spike time. Then the countdown process is a Markov process and the countdown sequence a Markov chain.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process, Proposition 1.3), <https://doi.org/10.48550/arXiv.0911.3462>.
