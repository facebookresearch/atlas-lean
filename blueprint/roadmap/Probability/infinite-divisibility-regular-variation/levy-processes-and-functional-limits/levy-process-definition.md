# Lévy process and characteristic exponent

An $\mathbb{R}^d$-valued Lévy process $(X_t)_{t \ge 0}$ is defined as a càdlàg process starting at $0$ with independent stationary increments and stochastic continuity, characterized by its Lévy exponent $\Psi(\xi)$.

Let $d \ge 1$ and let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space. An $\mathbb{R}^d$-valued stochastic process $X = (X_t)_{t \ge 0}$ is a **Lévy process** if:

1. $X_0 = 0$ almost surely;
2. **Independent increments:** for all $0 \le t_0 < t_1 < \dots < t_n$, the increments $X_{t_1} - X_{t_0}, \dots, X_{t_n} - X_{t_{n-1}}$ are mutually independent;
3. **Stationary increments:** for all $0 \le s \le t$, the law of $X_t - X_s$ equals the law of $X_{t - s}$;
4. **Stochastic continuity:** for every $\varepsilon > 0$ and $t \ge 0$, $\lim_{s \to t} \mathbb{P}(\|X_s - X_t\| > \varepsilon) = 0$;
5. **Càdlàg paths:** almost surely, $t \mapsto X_t$ is right-continuous with left limits.

Every marginal law $\mu_t$ of $X_t$ is infinitely divisible, and there is a unique continuous function $\Psi : \mathbb{R}^d \to \mathbb{C}$ with $\Psi(0) = 0$, called the **characteristic (Lévy) exponent**, such that

$$
\mathbb{E}\bigl[e^{i \langle \xi, X_t \rangle}\bigr] = e^{-t \Psi(\xi)} \qquad \text{for all } t \ge 0,\; \xi \in \mathbb{R}^d.
$$

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Skorokhod space D\[0,T\] with J1 metric](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-with-j1-metric.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Skorokhod space D\[0,T\] with J1 metric](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-with-j1-metric.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 1, Definition 1.6 and Theorem 7.10.
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter I, Section 1.
