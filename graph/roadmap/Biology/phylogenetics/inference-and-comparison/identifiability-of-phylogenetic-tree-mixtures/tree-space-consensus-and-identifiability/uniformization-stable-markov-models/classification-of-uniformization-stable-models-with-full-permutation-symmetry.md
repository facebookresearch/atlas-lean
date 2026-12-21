# Classification of uniformization stable models with full permutation symmetry

**Setting.** Let $\mathcal L_n$ be the real $n\times n$ matrices with zero row sums and $\mathcal L_n^+$ the rate matrices in this space, with nonnegative off-diagonal entries. A linear Markov model is an intersection $\mathcal L^+=\mathcal L\cap\mathcal L_n^+$ for a subspace $\mathcal L\subseteq\mathcal L_n$. It is nontrivial if it contains a nonzero matrix, and uniformization stable if $e^{tQ}-I_n\in\mathcal L^+$ for every $Q\in\mathcal L^+$ and $t\ge 0$.

Write $K_\sigma$ for the permutation matrix whose entry in position $(i,\sigma(i))$ is $1$ for each $i$. The group $S_n$ acts by simultaneous row and column permutation, $\sigma\cdot X=K_\sigma^TXK_\sigma$. The model has *full $S_n$-symmetry* if its minimal subspace $\mathrm{span}_{\mathbb R}(\mathcal L^+)$ is invariant under this action. For distinct $i,j$ put $L_{ij}=E_{ij}-E_{ii}$, where $E_{ij}$ is the matrix unit. Let $L_\sigma=K_\sigma-I_n$, $J=\frac1n\mathbf 1\mathbf 1^T-I_n$, and $R_i$ the rate matrix whose off-diagonal entries are $1$ in column $i$ and $0$ elsewhere.

**Decomposition.** For $n>3$, as $S_n$-modules, with $\{\lambda\}$ denoting the real Specht module of shape $\lambda$,

$$\mathcal L_n\cong\{n\}\oplus2\{n-1,1\}\oplus\{n-2,2\}\oplus\{n-2,1^2\}.$$

A non-zero $S_n$-submodule gives a non-trivial model iff it contains $\mathrm{span}(J)\cong\{n\}$.

**Theorem.** The nontrivial, linear, uniformization stable Markov models with full $S_n$ symmetry are exactly the intersections with $\mathcal L_n^+$ of the following subspaces. For $n>4$:

- constant input $\mathrm{CI}_n=\mathrm{span}(J)$ (dimension $1$; the $n$-state Jukes–Cantor model);
- equal input $\mathrm{EI}_n=\mathrm{span}(R_i:i\in[n])$ (dimension $n$);
- symmetric $\mathrm{Symm}_n=\mathrm{span}(L_{ij}+L_{ji})$ (dimension $\tfrac12n(n-1)$);
- $\mathrm{EI}_n+\mathrm{Symm}_n$ (dimension $\tfrac12(n+2)(n-1)$);
- doubly stochastic $\mathrm{DS}_n=\mathrm{span}(L_\sigma:\sigma\in S_n)$ (dimension $(n-1)^2$);
- general Markov $\mathrm{GM}_n=\mathcal L_n$ (dimension $n(n-1)$).

For $n=2$: $\mathrm{CI}_2$ and $\mathrm{GM}_2=\mathrm{EI}_2=\mathcal L_2$. For $n=3$, the $n>4$ list plus the cyclic group-based model $\mathrm{span}(L_\sigma:\sigma\in C_3)$ and its sum with $\mathrm{EI}_3$ (dimensions $2$ and $4$). For $n=4$, the $n>4$ list plus the Klein-group model K3ST, $\mathrm{span}(L_\sigma:\sigma\in V_4)$ (dimension $3$), and K3ST+F81, its sum with $\mathrm{EI}_4$ (dimension $6$). Here $C_3=A_3$ and $V_4$ consists of the identity and the three double transpositions.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 4 (Definitions 4.1, 4.2; Theorem 4.4; Lemmas 4.5, 4.6, 4.11–4.14; Theorem 4.15).
