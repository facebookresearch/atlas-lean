# Yaglom's exponential limit law for critical Galton–Watson processes

This node covers A. M. Yaglom's theorem (1947) (and A. N. Kolmogorov's 1938 survival asymptotic) for a critical Galton–Watson branching process $(Z_n)_{n \ge 0}$ started from $Z_0 = 1$ with offspring mean $m = \mathbb{E}[Z_1] = 1$ and finite nonzero variance $0 < \sigma^2 = \operatorname{Var}(Z_1) < \infty$. Although extinction is almost sure, the survival probability decays inversely with generation number (Kolmogorov, 1938),

$$
\mathbb{P}(Z_n > 0) \sim \frac{2}{n\,\sigma^2} \qquad (n \to \infty),
$$

and conditioned on survival to generation $n$, the rescaled population size converges in distribution to a standard exponential random variable (Yaglom, 1947):

$$
\lim_{n \to \infty} \mathbb{P}\!\left(\frac{2 Z_n}{n\,\sigma^2} > x \;\middle|\; Z_n > 0\right) = e^{-x} \qquad (x \ge 0).
$$

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Asymptotic iteration of the probability generating function $f_n(s)$ of a critical Galton–Watson process with $f'(1) = 1$ and $f''(1) = \sigma^2 \in (0, \infty)$, proving the basic reciprocal lemma $\frac{1}{1 - f_n(s)} - \frac{1}{1 - s} \sim \frac{\sigma^2}{2} n$ uniformly on $[0, 1)$.
2. Proof of Kolmogorov's survival asymptotic $\mathbb{P}(Z_n > 0) \sim 2 / (n\sigma^2)$.
3. Laplace-transform convergence $\mathbb{E}[e^{-\lambda \cdot 2 Z_n / (n\sigma^2)} \mid Z_n > 0] \to (1 + \lambda)^{-1}$ establishing Yaglom's exponential limit law.

## Sources

- A. M. Yaglom, "Certain limit theorems of the theory of branching random processes", *Doklady Akademii Nauk SSSR* 56 (1947), 795–798.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Die Grundlehren der mathematischen Wissenschaften, Vol. 196, Springer-Verlag, Berlin, 1972, Chapter I, Section 9.
