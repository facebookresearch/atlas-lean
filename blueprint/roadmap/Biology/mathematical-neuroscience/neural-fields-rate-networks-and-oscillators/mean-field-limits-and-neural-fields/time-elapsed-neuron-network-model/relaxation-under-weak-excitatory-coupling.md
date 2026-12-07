# Relaxation under weak excitatory coupling

This page concerns the time-elapsed neuron model when the refractory threshold depends weakly on the network activity, with excitatory coupling. It asks when the total firing rate of the network still tends to its steady state.

**Model.** Let $n(s,t)$ be the probability density of neurons whose last discharge was $s$ time units ago. With a firing rate that switches on after a refractory threshold depending on the network activity,

$$
\partial_t n + \partial_s n + \mathbf{1}_{\{s \ge \sigma(N(t))\}}\, n = 0, \qquad N(t) = n(0,t) = \int_{\sigma(N(t))}^\infty n(s,t)\,ds,
$$

with initial density $0 \le n^0 \le 1$, $\int n^0 = 1$. Here $N(t)$ is the total firing rate, and $\sigma(\cdot) \in (0,1)$ is the threshold, a Lipschitz continuous function with $\sigma' \le 0$, which models excitatory coupling. The constant $m$ bounds the coupling strength, and $\sigma^+ = \sup_{x \ge 0} \sigma(x) = \sigma(0)$ is the maximal refractory duration.

**Theorem.** Assume $0 \le -\sigma'(x) \le m < 1$, so that $N(t)$ is uniquely defined, and let $\bar N \in (0,1)$ be the unique solution of $\bar N(1 + \sigma(\bar N)) = 1$. If $\sigma(x) \le \sigma^+ < 1 - m\bar N$, then $N(t) \to \bar N$ exponentially fast.

## Sources

- Khashayar Pakdaman, Benoît Perthame and Delphine Salort, "Relaxation and Self-Sustained Oscillations in the Time Elapsed Neuron Network Model", *SIAM Journal on Applied Mathematics* 73 (2013), 1260–1279, <https://doi.org/10.1137/110847962>. Preprint version: arXiv:1109.3014 (2011), Theorem 2, <https://doi.org/10.48550/arXiv.1109.3014>.
