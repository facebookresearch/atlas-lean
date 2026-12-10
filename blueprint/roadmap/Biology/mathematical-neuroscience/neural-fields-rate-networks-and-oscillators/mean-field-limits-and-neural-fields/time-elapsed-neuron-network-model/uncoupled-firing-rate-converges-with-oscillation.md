# Uncoupled firing rate converges with oscillation

This page concerns the total firing rate of the time-elapsed neuron model when the neurons are not connected, so the refractory threshold is a constant. It asks how the firing rate behaves for large times and how it approaches its limit.

**Model.** Let $n(s,t)$ be the probability density of neurons whose last discharge was $s$ time units ago. With a constant refractory threshold $\sigma \in (0,1)$, the model reads

$$
\partial_t n + \partial_s n + \mathbf{1}_{\{s \ge \sigma\}}\, n = 0, \qquad N(t) = n(0,t) = \int_{\sigma}^\infty n(s,t)\,ds,
$$

with initial density $0 \le n^0 \le 1$, $\int n^0 = 1$. Here $N(t)$ is the total firing rate, and $\mathbf{1}_{\{s \ge \sigma\}}$ equals $1$ when $s \ge \sigma$ and $0$ otherwise. Let $N^* = \frac{1}{1 + \sigma}$, the firing rate of the stationary state.

**Proposition.** If $\sigma \in (0,1)$ is constant, then $N(t) \to N^*$ exponentially, and $N(t) - N^*$ changes sign: every interval of length $\sigma$ contains a time with $N(t_0) = N^*$, that time being called $t_0$.

## Sources

- Khashayar Pakdaman, Benoît Perthame and Delphine Salort, "Relaxation and Self-Sustained Oscillations in the Time Elapsed Neuron Network Model", *SIAM Journal on Applied Mathematics* 73 (2013), 1260–1279, <https://doi.org/10.1137/110847962>. Preprint version: arXiv:1109.3014 (2011), Proposition 2, <https://doi.org/10.48550/arXiv.1109.3014>.
