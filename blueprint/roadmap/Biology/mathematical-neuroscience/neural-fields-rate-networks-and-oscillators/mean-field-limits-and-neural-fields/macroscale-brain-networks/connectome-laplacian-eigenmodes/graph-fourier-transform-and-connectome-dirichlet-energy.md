# Graph Fourier transform and band-limited Dirichlet optimality on connectomes

Representing a brain activity map in the orthonormal normalized-Laplacian eigenbasis yields an isometric graph Fourier transform whose first $K$ harmonics minimize worst-case and total subspace Dirichlet energy.

**Theorem.** Let $\mathcal{L} = U\Lambda U^\top$ be the symmetric normalized connectome Laplacian with orthonormal eigenmodes $u_1, \dots, u_N$ and ordered eigenvalues $0 = \lambda_1 \le \dots \le \lambda_N \le 2$. For any activity map $x \in \mathbb{R}^N$ and integer $1 \le K < N$, define its *graph Fourier transform* $\hat{x} = U^\top x$ and $K$-mode low-pass projection $P_K x = \sum_{k=1}^K \hat{x}_k u_k$.

1. *Parseval energy splitting:* $\|x\|_2^2 = \|P_K x\|_2^2 + \|x - P_K x\|_2^2$.

2. *Minimal-Dirichlet subspace optimality:* Among all $K$-dimensional subspaces $W \subseteq \mathbb{R}^N$, the low-frequency span $W_K = \operatorname{span}(u_1, \dots, u_K)$ achieves the minimum worst-case unit-norm Dirichlet energy $\max_{x \in W, \|x\|_2 = 1} x^\top\mathcal{L} x = \lambda_K$ and minimizes the total Dirichlet trace $\sum_{j=1}^K w_j^\top\mathcal{L} w_j$ over orthonormal $K$-frames at $\sum_{k=1}^K \lambda_k$.

**Derivation.** Orthogonality of $U$ gives Parseval's identity, and the normalized-Laplacian eigenscore decomposition expresses the Rayleigh quotient as $\sum_{k=1}^N \lambda_k \hat{x}_k^2 / \|x\|_2^2$. Since $\lambda_k \ge \lambda_{K+1}$ for $k > K$, dropping the first $K$ nonnegative terms yields $\lambda_{K+1}\|x - P_K x\|_2^2 \le x^\top\mathcal{L} x$. Part 2 follows from the Courant–Fischer min-max theorem and Ky Fan's (1949) trace variational principle for the symmetric matrix $\mathcal{L}$.

## Depends on

- [Normalized](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized.md)
- [Normalized quadratic](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-quadratic.md)
- [Sum eigenscore sq](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/sum-eigenscore-sq.md)
- [Rayleigh eq sum eigenscore](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/rayleigh-eq-sum-eigenscore.md)
- [Exists head submodule](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-head-submodule.md)
- [Exists unit ge of submodule](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)

## Proof depends on

- [Normalized](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized.md)
- [Normalized quadratic](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-quadratic.md)
- [Sum eigenscore sq](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/sum-eigenscore-sq.md)
- [Rayleigh eq sum eigenscore](../../../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/rayleigh-eq-sum-eigenscore.md)
- [Exists head submodule](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-head-submodule.md)
- [Exists unit ge of submodule](../../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)

## Expansion

Derived here, not stated in the cited sources: whenever $\lambda_{K+1} > 0$, the high-frequency truncation residual is bounded by the normalized Dirichlet energy $x^\top \mathcal{L} x$,

$$
\|x - P_K x\|_2^2 = \sum_{k=K+1}^N \hat{x}_k^2 \le \frac{x^\top \mathcal{L} x}{\lambda_{K+1}},
$$

which follows by dropping the first $K$ nonnegative terms of the Rayleigh-quotient expansion, as in the Derivation.

## Sources

- K. Fan, "On a theorem of Weyl concerning eigenvalues of linear transformations I," *Proceedings of the National Academy of Sciences* 35(11) (1949), 652–655. <https://doi.org/10.1073/pnas.35.11.652>
- S. Atasoy, I. Donnelly, and J. Pearson, "Human brain networks function in connectome-specific harmonic waves," *Nature Communications* 7 (2016), 10340. <https://doi.org/10.1038/ncomms10340>
- W. Huang, T. A. W. Bolton, J. D. Medaglia, D. S. Bassett, A. Ribeiro, and D. Van De Ville, "A graph signal processing perspective on functional brain imaging," *Proceedings of the IEEE* 106(5) (2018), 868–885. <https://doi.org/10.1109/JPROC.2018.2798928>
