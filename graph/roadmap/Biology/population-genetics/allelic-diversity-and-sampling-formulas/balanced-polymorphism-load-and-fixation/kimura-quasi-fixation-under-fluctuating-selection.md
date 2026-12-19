# Kimura's quasi-fixation under randomly fluctuating selection

When the selective advantage of an allele fluctuates randomly from generation to generation with mean zero on the log scale, the logit of its frequency is a random walk; in an infinite population the frequency is then concentrated ever closer to $0$ or $1$ without being fixed, which Kimura called quasi-fixation.

Let an allele in an infinite population with genic selection have fitness $e^{s_t}$ relative to $1$ for the alternative allele in generation $t$, where $s_1, s_2, \dots$ are independent and identically distributed with $\mathbb{E}[s_t] = 0$ and $0 < \operatorname{Var}(s_t) = V < \infty$, and let $x_0 \in (0,1)$; selection gives $x_{t+1} = x_te^{s_t}/(1 - x_t + x_te^{s_t})$.

**Theorem (Kimura, 1954).** Under the hypotheses above, $y_t = \log(x_t/(1-x_t))$ satisfies $y_{t+1} = y_t + s_t$ exactly, so $y_t$ is a mean-zero random walk, and for every $0 < \epsilon < 1/2$

$$
\lim_{t \to \infty} \mathbb{P}\big(\epsilon < x_t < 1 - \epsilon\big) = 0, \qquad \mathbb{P}\big(0 < x_t < 1\ \text{for all } t\big) = 1,
$$

while almost surely $\limsup_t x_t = 1$ and $\liminf_t x_t = 0$, so the frequency does not converge: concentration near the boundaries holds in probability at each late time, not almost surely. In Kimura's diffusion approximation this corresponds to the logit performing Brownian motion with variance $V$ per generation; with the Itô reading of a diffusion with zero total drift the logit would instead acquire the drift $V(2x-1)/2$.

## Depends on

- [One generation of haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)

## Proof depends on

- [One generation of haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Genic selection with log-fitness fluctuations and the exact logit random walk.
2. Central limit behaviour and concentration of $x_t$ near the boundaries in probability.
3. Recurrence of the walk, absence of almost-sure convergence, and the diffusion convention.

## Sources

- [M. Kimura, *Process leading to quasi-fixation of genes in natural populations due to random fluctuation of selection intensities*, Genetics 39 (1954), 280–295](https://doi.org/10.1093/genetics/39.3.280)
