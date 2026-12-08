# S_n-decomposition of zero row sum matrices

This page describes how the space of real $n\times n$ matrices with zero row sums splits into irreducible pieces when the symmetric group $S_n$ permutes rows and columns together, for $n>3$.

**Setting.** Let $\mathcal L_n$ be the real vector space of real $n\times n$ matrices whose row sums are all zero. $S_n$ acts on matrices by simultaneous row and column permutation, $\sigma\cdot X=K_\sigma^TXK_\sigma$, where $K_\sigma$ is the $n\times n$ permutation matrix of $\sigma$. This action keeps row sums zero, so $\mathcal L_n$ is an $S_n$-module. For an integer partition $\lambda$ of $n$, $\{\lambda\}$ denotes, up to isomorphism, the irreducible $S_n$-module labelled by $\lambda$. Here $\{n\}$ is the trivial module, $\{n-1,1\}$ is the module with $\mathbb R^n\cong\{n\}\oplus\{n-1,1\}$ under permutation of coordinates, $1^2$ stands for two parts equal to $1$, and $2\{n-1,1\}$ is the direct sum of two copies of $\{n-1,1\}$.

**Theorem.** For $n>3$, as $S_n$-modules, $\mathcal L_n\cong\{n\}\oplus2\{n-1,1\}\oplus\{n-2,2\}\oplus\{n-2,1^2\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 4, Theorem 4.4.
