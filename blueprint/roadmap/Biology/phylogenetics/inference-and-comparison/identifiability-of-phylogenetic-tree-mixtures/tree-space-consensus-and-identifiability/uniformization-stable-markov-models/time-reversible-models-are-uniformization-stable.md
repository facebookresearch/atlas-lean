# Time-reversible models are uniformization stable

**Setting.** For a strictly positive distribution $\pi=(\pi_1,\dots,\pi_n)$ let $D(\pi)=\mathrm{diag}(\pi)$. A rate matrix $Q=(q_{ij})$ is time-reversible with respect to $\pi$ if it satisfies detailed balance $\pi_iq_{ij}=\pi_jq_{ji}$, i.e. $D(\pi)Q=Q^TD(\pi)$. Define

$$\mathrm{GTR}_\pi=\{Q\in\mathcal L_n: D(\pi)Q=Q^TD(\pi)\},\qquad \mathrm{GTR}_\pi^+=\mathrm{GTR}_\pi\cap\mathcal L_n^+,$$

and the general time-reversible model $\mathrm{GTR}^+=\bigcup_\pi\mathrm{GTR}_\pi^+$, where $\mathcal L_n$ are the zero row sum matrices and $\mathcal L_n^+$ the rate matrices.

Every $Q\in\mathrm{GTR}_\pi$ can be written as $Q=SD(\pi)+\mathrm{diag}(Q)$ with $S$ symmetric with zero diagonal; write $Q=Q(s,\pi)$, where $s$ lists the off-diagonal entries of $S$. For $\sigma\in S_n$ let $K_\sigma$ be the permutation matrix with $e_iK_\sigma=e_{\sigma(i)}$. For a permutation group $G\le S_n$ (Definition 3.6 of the source),

$$\mathrm{TR}_{(\pi,G)}=\{Q(s,\pi)\in\mathrm{GTR}_\pi: K_\sigma^{-1}Q(s,\pi)K_\sigma=Q(s,\pi K_\sigma)\ \text{for all }\sigma\in G\},\qquad \mathrm{TR}^+_{(\pi,G)}=\mathrm{TR}_{(\pi,G)}\cap\mathcal L_n^+,$$

equivalently $K_\sigma^{-1}SK_\sigma=S$ for all $\sigma\in G$: the symmetry is imposed on $S$, and $\sigma$ permutes $\pi$, so $G$ acts on the whole model rather than on each $\mathrm{TR}_{(\pi,G)}$. This differs from the equivariant models of Draisma and Kuttler, as Section 3.1 of the source notes; with this definition $G=D_4$ gives HKY.

**Lemma.** For any fixed $D\in\mathrm{Mat}_n(\mathbb R)$, $\mathrm{Comm}^T(D)=\{A: DA=A^TD\}$ is a Jordan subalgebra of $\mathrm{Mat}_n(\mathbb R)$. Hence $\mathrm{GTR}_\pi=\mathrm{Comm}^T(D(\pi))\cap\mathcal L_n$ is a Jordan algebra.

**Theorem.**
1. For each $\pi$, $\mathrm{GTR}_\pi^+$ is uniformization stable: $e^{Qt}-I_n\in\mathrm{GTR}_\pi^+$ for all $Q\in\mathrm{GTR}_\pi^+$, $t\ge0$.
2. The general time-reversible model $\mathrm{GTR}^+$ is uniformization stable, and for $n>2$ it is not a linear model.
3. The Tamura–Nei 1993 model is uniformization stable.
4. For a permutation group $G\le S_n$, the $G$-equivariant time-reversible model $\mathrm{TR}_G^+=\bigcup_\pi\mathrm{TR}^+_{(\pi,G)}$ is uniformization stable if and only if each $\mathrm{TR}^+_{(\pi,G)}$ is.

## Depends on

- [Uniformization stability is equivalent to a Jordan algebra](uniformization-stability-is-equivalent-to-a-jordan-algebra.md)

## Expansion

For $A,B\in\mathrm{Comm}^T(D)$, $D(AB+BA)=(A^TB^T+B^TA^T)D=(AB+BA)^TD$, so the Jordan product stays in the set (the ordinary product does not, which is why GTR is not a Lie–Markov model). $\mathrm{GTR}_\pi$ is spanned by its own rate matrices $\hat L_{ij}=\pi_jL_{ij}+\pi_iL_{ji}$, so it is the minimal subspace of the linear model $\mathrm{GTR}_\pi^+$, and the equivalence theorem gives item 1. Item 2 follows because $\mathrm{GTR}^+$ is the union of the uniformization stable models $\mathrm{GTR}_\pi^+$; for $n=2$ every chain is reversible, while for $n>2$ an explicit sum of reversible rate matrices that is a rate matrix but not reversible shows non-linearity. Each fixed-$\pi$ slice of the Tamura–Nei model is a minimal linear model whose span is a Jordan algebra, giving item 3. Item 4 only reduces the question to the fixed-$\pi$ pieces $\mathrm{TR}_{(\pi,G)}$; it does not make $G$-equivariant reversible models uniformization stable in general: for $G=D_4$ the model is HKY, and the source shows that $\mathrm{HKY}_\pi$ is not a Jordan algebra, so HKY is not uniformization stable.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 3 (Lemmas 3.1, 3.2, 3.7; Theorems 3.3, 3.5; Corollary 3.4; Definition 3.6).
