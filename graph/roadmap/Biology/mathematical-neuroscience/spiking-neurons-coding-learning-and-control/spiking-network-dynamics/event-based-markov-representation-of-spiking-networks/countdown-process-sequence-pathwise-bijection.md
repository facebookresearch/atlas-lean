# Countdown process–sequence pathwise bijection

This page compares two event-based descriptions of a stochastic spiking network. One is the continuous-time countdown process, which tracks each neuron's time to its next spike. The other is the discrete countdown sequence, which samples that process at the spike times.

**Countdown process.** In a network of $N$ spiking neurons, let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$, whose law depends only on the current countdown value $X^{(j)}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The spike times $t_1 < t_2 < \dots$ are the times at which some countdown reaches $0$. The embedded *countdown sequence* $(X_n, t_n)$ records the countdowns $X_n = X(t_n^+)$ just after the $n$-th spike time $t_n$.

**Proposition.** For a network of $N$ spiking neurons with countdown process $X(t)$ and countdown sequence $(X_n, t_n)$, the continuous-time countdown process and the discrete countdown sequence are in pathwise one-to-one correspondence.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process, Proposition 1.1), <https://doi.org/10.48550/arXiv.0911.3462>.
