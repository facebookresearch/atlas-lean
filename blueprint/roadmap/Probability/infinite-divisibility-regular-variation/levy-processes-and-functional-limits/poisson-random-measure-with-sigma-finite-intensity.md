# Poisson random measure with σ-finite intensity

Let $(E, \mathcal{E}, \mu)$ be a $\sigma$-finite measure space. A **Poisson random measure** on $E$ with intensity $\mu$ is a random measure $N$ on $(E, \mathcal{E})$, with values in $\{0, 1, 2, \dots\} \cup \{\infty\}$ on each set, such that:

1. for every $A \in \mathcal{E}$, $N(A)$ is Poisson distributed with mean $\mu(A)$ when $\mu(A) < \infty$, and $N(A) = \infty$ almost surely when $\mu(A) = \infty$;
2. for pairwise disjoint $A_1, \dots, A_k \in \mathcal{E}$, the random variables $N(A_1), \dots, N(A_k)$ are independent.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017), Definition 3.1, with (1.4) for $\mathrm{Po}(\infty)$, <https://doi.org/10.1017/9781316104477>. They state it for an s-finite intensity, which includes every $\sigma$-finite one.
