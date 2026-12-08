# Sn-symmetric model nontrivial iff it contains J

This page asks when a linear Markov model whose defining subspace is invariant under simultaneous permutation of the states contains a non-zero rate matrix. It answers in terms of the one rate matrix that every permutation fixes.

**Setting.** Let $\mathcal L_n$ be the real vector space of real $n\times n$ matrices whose row sums are all zero. Let $\mathcal L_n^+\subseteq\mathcal L_n$ be the set of rate matrices, which are the matrices in $\mathcal L_n$ with non-negative off-diagonal entries. $S_n$ acts on matrices by simultaneous row and column permutation, $\sigma\cdot X=K_\sigma^TXK_\sigma$, where $K_\sigma$ is the $n\times n$ permutation matrix of $\sigma$. An $S_n$-submodule is a linear subspace $\mathcal L\subseteq\mathcal L_n$ that is closed under this action. It gives the model $\mathcal L^+=\mathcal L\cap\mathcal L_n^+$, and this model is non-trivial if it contains a non-zero rate matrix. Let $J=\frac1n\mathbf 1\mathbf 1^T-I_n$, where $\mathbf 1$ is the all-ones column vector and $I_n$ is the identity matrix. So $J$ is the rate matrix with all off-diagonal entries equal to $\frac1n$. Because $K_\sigma^TJK_\sigma=J$ for every $\sigma$, $\mathrm{span}(J)$ (its real linear span) is a copy of the trivial $S_n$-module $\{n\}$.

**Lemma.** A non-zero $S_n$-submodule gives a non-trivial model iff it contains $\mathrm{span}(J)\cong\{n\}$.

## Depends on

None.

## Proof depends on

- [S_n-decomposition of zero row sum matrices](s-n-decomposition-of-zero-row-sum-matrices.md)

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 4, Lemma 4.5.
