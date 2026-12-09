# Robust testability of tensor codes

This page defines robust testability of a tensor code. The notion compares how far a matrix is from having all its columns in one code and all its rows in another with how far the matrix is from the tensor code itself.

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes, and view words of length $n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in $C_1$ and whose rows lie in $C_2$. Write $C_1 \otimes \mathbb{F}_2^{n_2}$ for the matrices whose columns lie in $C_1$, and $\mathbb{F}_2^{n_1} \otimes C_2$ for the matrices whose rows lie in $C_2$. For a matrix $f$ and a set $S$ of $n_1 \times n_2$ matrices, the relative Hamming distance is $\mathrm{dist}(f, S) = \min_{g \in S} |f - g| / (n_1 n_2)$, where $|\cdot|$ is Hamming weight, the number of nonzero entries. Let $\tau > 0$.

**Definition.** The tensor code is **$\tau$-robustly testable** if for every $f \in \mathbb{F}_2^{n_1 \times n_2}$,

$$
\tfrac12 \bigl( \mathrm{dist}(f, C_1 \otimes \mathbb{F}_2^{n_2}) + \mathrm{dist}(f, \mathbb{F}_2^{n_1} \otimes C_2) \bigr) \ge \tau \cdot \mathrm{dist}(f, C_1 \otimes C_2)
$$

in relative Hamming distance.

## Depends on

- [Minimum distance of a binary code](../locally-testable-codes/distance.md)

## Proof depends on

None.

## Sources

- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808, Definition 2.5.
