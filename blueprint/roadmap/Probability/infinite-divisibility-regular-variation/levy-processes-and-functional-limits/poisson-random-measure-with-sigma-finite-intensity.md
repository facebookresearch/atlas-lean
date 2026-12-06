# Poisson random measure with σ-finite intensity

Let $(E, \mathcal{E}, \mu)$ be a $\sigma$-finite measure space. A **Poisson random measure** on $E$ with intensity $\mu$ is a random measure $N$ on $(E, \mathcal{E})$, with values in $\{0, 1, 2, \dots\} \cup \{\infty\}$ on each set, such that:

1. for every $A \in \mathcal{E}$, $N(A)$ is Poisson distributed with mean $\mu(A)$ when $\mu(A) < \infty$, and $N(A) = \infty$ almost surely when $\mu(A) = \infty$;
2. for pairwise disjoint $A_1, \dots, A_k \in \mathcal{E}$, the random variables $N(A_1), \dots, N(A_k)$ are independent.

The intensities $\operatorname{Leb} \otimes \nu$ of the jumps of a Lévy process and $\operatorname{Leb} \otimes n$ of Brownian excursions are $\sigma$-finite but infinite.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 4, Section 19.
- J. F. C. Kingman, *Poisson Processes*, Oxford Studies in Probability 3, Oxford University Press (1993), Chapter 2.
