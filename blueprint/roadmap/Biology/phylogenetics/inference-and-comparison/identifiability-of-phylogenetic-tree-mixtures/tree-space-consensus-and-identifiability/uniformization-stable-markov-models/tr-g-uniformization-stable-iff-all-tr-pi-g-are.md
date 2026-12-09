# TR_G uniformization stable iff all TR_(pi,G) are

This page concerns time-reversible models that carry a symmetry under a group of state permutations. It asks how uniformization stability of the whole equivariant model relates to uniformization stability of its pieces with a fixed stationary distribution.

**Setting.** Let $\mathcal L_n$ be the $n\times n$ zero row sum matrices and $\mathcal L_n^+$ the rate matrices, which are the zero row sum matrices with non-negative off-diagonal entries. A set $\mathcal M\subseteq\mathcal L_n^+$ is *uniformization stable* if $e^{Qt}-I_n\in\mathcal M$ for all $Q\in\mathcal M$ and $t\ge0$, where $e^{Qt}$ is the matrix exponential and $I_n$ the identity matrix. For a strictly positive distribution $\pi=(\pi_1,\dots,\pi_n)$ let $D(\pi)=\mathrm{diag}(\pi)$. A rate matrix $Q=(q_{ij})$ is time-reversible with respect to $\pi$ if it satisfies detailed balance $\pi_iq_{ij}=\pi_jq_{ji}$, i.e. $D(\pi)Q=Q^TD(\pi)$. Let $\mathrm{GTR}_\pi=\{Q\in\mathcal L_n: D(\pi)Q=Q^TD(\pi)\}$.

Every $Q\in\mathrm{GTR}_\pi$ can be written as $Q=SD(\pi)+\mathrm{diag}(Q)$, where $S$ is symmetric with zero diagonal and $\mathrm{diag}(Q)$ is the diagonal matrix of the diagonal entries of $Q$. Write $Q=Q(s,\pi)$, where $s$ lists the off-diagonal entries of $S$. Let $S_n$ be the symmetric group on $\{1,\dots,n\}$. For $\sigma\in S_n$, let $K_\sigma$ be the permutation matrix with $e_iK_\sigma=e_{\sigma(i)}$, where $e_i$ is the $i$-th standard row vector. For a permutation group $G\le S_n$,

$$\mathrm{TR}_{(\pi,G)}=\{Q(s,\pi)\in\mathrm{GTR}_\pi: K_\sigma^{-1}Q(s,\pi)K_\sigma=Q(s,\pi K_\sigma)\ \text{for all }\sigma\in G\},\qquad \mathrm{TR}^+_{(\pi,G)}=\mathrm{TR}_{(\pi,G)}\cap\mathcal L_n^+,$$

equivalently $K_\sigma^{-1}SK_\sigma=S$ for all $\sigma\in G$. The symmetry is imposed on $S$ while $\sigma$ permutes $\pi$, so $G$ acts on the whole model rather than on each $\mathrm{TR}_{(\pi,G)}$. This differs from the equivariant models of Draisma and Kuttler, as Section 3.1 of the source notes; with this definition $G=D_4$ gives HKY.

**Lemma.** For a permutation group $G\le S_n$, the $G$-equivariant time-reversible model $\mathrm{TR}_G^+=\bigcup_\pi\mathrm{TR}^+_{(\pi,G)}$ is uniformization stable if and only if each $\mathrm{TR}^+_{(\pi,G)}$ is.

## Depends on

None.

## Proof depends on

None.

## Expansion

The lemma only reduces the question to the fixed-$\pi$ pieces $\mathrm{TR}_{(\pi,G)}$. It does not make $G$-equivariant reversible models uniformization stable in general. For $G=D_4$ the model is HKY, and the source shows that $\mathrm{HKY}_\pi$ is not a Jordan algebra, so HKY is not uniformization stable.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Lemma 3.7.
