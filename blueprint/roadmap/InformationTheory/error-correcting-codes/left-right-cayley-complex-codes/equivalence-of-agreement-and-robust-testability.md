# Equivalence of agreement and robust testability

This page compares two testability notions for a tensor code of two linear codes, agreement testability and robust testability. It asks how the two notions relate when both component codes have positive relative distance.

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes, and view words of length $n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in $C_1$ and whose rows lie in $C_2$. The relative distance of $C_i$ is $\delta_i = \frac{1}{n_i} \min_{x \in C_i \setminus \{0\}} |x|$, where $|\cdot|$ is Hamming weight. The two notions are $\kappa$-agreement testability and $\tau$-robust testability of $C_1 \otimes C_2$, for $\kappa, \tau > 0$, as defined on the pages linked below.

**Lemma.** When $C_1$ and $C_2$ have positive relative distance the two notions are equivalent up to constants depending on $\kappa$ or $\tau$ and the distances. That is, if $C_1 \otimes C_2$ is $\tau$-robustly testable, then it is $\kappa$-agreement testable for some $\kappa > 0$ depending on $\tau$, $\delta_1$ and $\delta_2$. If $C_1 \otimes C_2$ is $\kappa$-agreement testable, then it is $\tau$-robustly testable for some $\tau > 0$ depending on $\kappa$, $\delta_1$ and $\delta_2$.

## Depends on

- [Minimum distance of a binary code](../locally-testable-codes/distance.md)
- [Agreement testability of tensor codes](agreement-testability-of-tensor-codes.md)
- [Robust testability of tensor codes](robust-testability-of-tensor-codes.md)

## Proof depends on

- [Minimum distance of a binary code](../locally-testable-codes/distance.md)
- [Agreement testability of tensor codes](agreement-testability-of-tensor-codes.md)
- [Robust testability of tensor codes](robust-testability-of-tensor-codes.md)

## Sources

- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808, Lemma 2.9 (proved in the appendix).
