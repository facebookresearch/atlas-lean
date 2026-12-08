# Fluid-limit convergence of the finite-n supermarket model

As the number of servers $n$ tends to infinity, the empirical queue-length tail process of the finite-$n$ supermarket model $\mathrm{SQ}(d)$ converges on every finite time horizon to the deterministic solution of the mean-field ODE, and for $d = 2$ its stationary distribution concentrates on the doubly exponential fixed point.

Consider the finite-$n$ [supermarket model $\mathrm{SQ}(d)$](supermarket-queueing-model-sq-d.md) with arrival rate $\lambda \in (0, 1)$, $d \ge 2$, and empirical tail vector $s^{(n)}(t) = (s_i^{(n)}(t))_{i \ge 0}$ initialized from $s^{(n)}(0) \to s(0)$ in $\ell_1$.

**Theorem (Mitzenmacher; Vvedenskaya–Dobrushin–Karpelevich).**

**1. Finite-horizon fluid limit (Kurtz's theorem — Mitzenmacher, Section 3).** For every finite time horizon $T > 0$ and every $\varepsilon > 0$,

$$
\lim_{n \to \infty} \mathbb{P}\!\left(\sup_{0 \le t \le T} \|s^{(n)}(t) - s(t)\|_1 > \varepsilon\right) = 0,
$$

where $s(t)$ is the unique solution of the [supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md) starting from $s(0)$ (with explicit exponential-in-$n$ error bounds from Kurtz's density-dependent jump Markov process theorem).

**2. Stationary-measure concentration for $d = 2$ (Vvedenskaya–Dobrushin–Karpelevich, Theorem 2).** For $d = 2$, the unique stationary probability measures $\pi^{(n)}$ of the finite-$n$ $\mathrm{SQ}(2)$ Markov chains converge weakly as $n \to \infty$ to the Dirac point mass $\delta_{s^*}$ concentrated at the doubly exponential equilibrium $s_i^* = \lambda^{2^i - 1}$.

## Expansion

This frontier umbrella node records the finite-$n$-to-mean-field limit theorems for $\mathrm{SQ}(d)$ and decomposes into the following atomic prerequisites:

- **Finite-dimensional truncation bridge from Kurtz's theorem:** reduce the infinite-dimensional supermarket tail vector $s^{(n)}(t)$ to finite-dimensional truncated coordinates so that [Kurtz's law of large numbers for density-dependent chains](../../../../../Probability/markov-chains/density-dependent-markov-chains/kurtz-law-of-large-numbers-for-density-dependent.md) yields the uniform finite-horizon convergence bound.
- **Lipschitz well-posedness and exponential convergence of the $\mathrm{SQ}(d)$ ODE:** prove existence, uniqueness, quasimonotonicity, and exponential convergence $\|s(t) - s^*\|_w \le c e^{-\delta t}$ in a weighted $\ell_1$ norm (Mitzenmacher, Theorem 3).
- **Tightness and stationary-measure concentration:** establish tightness of the stationary laws $\{\pi^{(n)}\}$ by stochastic domination against $n$ independent $M/M/1$ queues, then deduce weak convergence $\pi^{(n)} \Rightarrow \delta_{s^*}$ (Vvedenskaya–Dobrushin–Karpelevich, Theorem 2 for $d = 2$).

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)

## Proof depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)
- [Kurtz's law of large numbers for density-dependent chains](../../../../../Probability/markov-chains/density-dependent-markov-chains/kurtz-law-of-large-numbers-for-density-dependent.md)

## Sources

- M. Mitzenmacher, "The Power of Two Choices in Randomized Load Balancing", *IEEE Transactions on Parallel and Distributed Systems* 12(10):1094–1104, 2001, [doi:10.1109/71.963420](https://doi.org/10.1109/71.963420), Section 2.3 (Theorem 3) and Section 3.
- N. D. Vvedenskaya, R. L. Dobrushin and F. I. Karpelevich, "Queueing System with Selection of the Shortest of Two Queues: An Asymptotic Approach", *Problems of Information Transmission* 32(1):15–27, 1996, Section 3, Theorem 2.
