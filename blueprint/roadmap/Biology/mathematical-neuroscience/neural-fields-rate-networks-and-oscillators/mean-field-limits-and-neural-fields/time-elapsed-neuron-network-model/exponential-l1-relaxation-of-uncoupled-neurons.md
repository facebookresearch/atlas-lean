# Exponential L1 relaxation of uncoupled neurons

This page concerns the time-elapsed neuron model when the neurons are not connected, so the refractory threshold is a constant. It asks how the density of neurons, structured by the time elapsed since their last discharge, behaves for large times.

**Model.** Let $n(s,t)$ be the probability density of neurons whose last discharge was $s$ time units ago. With a constant refractory threshold $\sigma \in (0,1)$, the firing rate switches on after the threshold, and the model reads

$$
\partial_t n + \partial_s n + \mathbf{1}_{\{s \ge \sigma\}}\, n = 0, \qquad N(t) = n(0,t) = \int_{\sigma}^\infty n(s,t)\,ds,
$$

with initial density $n^0 = n(\cdot,0)$, $0 \le n^0 \le 1$, $\int n^0 = 1$. Here $N(t)$ is the total firing rate, and $\mathbf{1}_{\{s \ge \sigma\}}$ equals $1$ when $s \ge \sigma$ and $0$ otherwise. Write $(s - \sigma)_+ = \max(s - \sigma, 0)$.

**Theorem.** If $\sigma \in (0,1)$ is constant, the solution converges exponentially in $L^1$ to the stationary state

$$
A(s) = N^* e^{-(s - \sigma)_+}, \qquad N^* = \frac{1}{1 + \sigma},
$$

i.e. $\int_0^\infty |n(s,t) - A(s)|\,ds \le C e^{-\mu t}\int_0^\infty |n^0 - A|\,ds$ for some $C, \mu > 0$.

## Sources

- Khashayar Pakdaman, Benoît Perthame and Delphine Salort, "Relaxation and Self-Sustained Oscillations in the Time Elapsed Neuron Network Model", *SIAM Journal on Applied Mathematics* 73 (2013), 1260–1279, <https://doi.org/10.1137/110847962>. Preprint version: arXiv:1109.3014 (2011), Theorem 1, <https://doi.org/10.48550/arXiv.1109.3014>.
