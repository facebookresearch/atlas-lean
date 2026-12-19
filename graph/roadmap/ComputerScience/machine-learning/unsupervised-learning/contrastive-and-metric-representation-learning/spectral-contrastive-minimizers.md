# Global minimizers of the spectral contrastive loss

In the population augmentation graph on $X$, write $N=|X|$ and let $1=\gamma_1\ge\cdots\ge\gamma_N\ge 0$ be the eigenvalues of the normalized adjacency matrix $\bar A$, counted with multiplicity. For an integer $1\le k\le N$ and a map $f:X\to\mathbb R^k$, let $F$ have rows $\sqrt{w_x}\,f(x)^\top$, where $w_x$ denotes the degree of $x$.

The following conditions are equivalent:

1. The map $f$ minimizes $\mathcal L$ over all maps $X\to\mathbb R^k$.
2. The matrix $F$ minimizes $\|\bar A-HH^\top\|_F^2$ over all real $N\times k$ matrices $H$.
3. For some orthogonal $k\times k$ matrix $Q$ and some ordered orthonormal eigenbasis $v_1,\ldots,v_N$ of $\bar A$ with $\bar A v_i=\gamma_i v_i$,

    $$
    F=[v_1\ \cdots\ v_k]\operatorname{diag}(\sqrt{\gamma_1},\ldots,\sqrt{\gamma_k})Q.
    $$

The choice of basis includes ties across the cutoff. A zero eigenvalue gives a zero column before multiplication by $Q$, not necessarily afterwards.

## Expansion

- The step from condition 1 to condition 3 uses the equality case of symmetric low-rank approximation: for a positive semidefinite $\bar A$, every minimizer $H$ of $\|\bar A-HH^\top\|_F^2$ over real $N\times k$ matrices has the form in condition 3, including ties across the cutoff. The linked Eckart–Young pages give the optimal value, a minimizer, and uniqueness only under a strict gap, and Chen and Li (equation (3) and the following paragraph, p. 7) give the optimality of the truncation for any fixed order of tied eigenvalues. State that equality case on its own page from a settled source and link it under `## Proof depends on`.

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)
- [Population spectral contrastive loss](population-spectral-contrastive-loss.md)
- [Squared Frobenius norm](../../../../Probability/linear-models-multivariate/principal-component-analysis/frob-sq-eq-norm-sq.md)
- [Ordered orthonormal eigenbasis of a symmetric matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenbasis.md)

## Proof depends on

- [Spectral contrastive loss as a matrix approximation objective](spectral-contrastive-matrix-approximation.md)
- [Eckart–Young, best-approximation form](../../../../Probability/linear-models-multivariate/principal-component-analysis/is-least-frobenius-sub-sq.md)
- [Eckart–Young, uniqueness](../../../../Probability/linear-models-multivariate/principal-component-analysis/eq-trunc-svd-of-frobenius-sub-sq-le.md)
- [The kernel PCA Gram matrix is positive semidefinite](../../../../Probability/linear-models-multivariate/kernel-principal-component-analysis/pos-semidef-gram.md) for the Gram matrix of the degree-normalized augmentation probabilities.
- [Normalized eq sub](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-eq-sub.md)
- [Eigenvalues mem Icc](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/eigenvalues-mem-icc.md)
- [Exists eigenvalue zero](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/exists-eigenvalue-zero.md)

## Sources

- Mathlib v4.36.0, [`Matrix.eigenvalues_self_mul_conjTranspose_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/PosDef.lean#L66-L68) (nonnegativity for a Gram matrix).
- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3.2, equation (4) and the paragraph following it, p. 5 (form of a minimizing factor).
- HaoChen et al., [NeurIPS 2021 supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Supplemental.zip), `supp/main.pdf`, §C.4, Lemma C.8 and the factorization in the proof of Theorem C.3, pp. 18–20.
- HaoChen et al., [long version, arXiv:2106.04156v7](https://arxiv.org/pdf/2106.04156v7), §3.3, p. 11 (largest eigenvalue) and Lemma B.8, equations (20) and (21), p. 30 (same change of variables).
- J. Chen and X. Li, [*Model-free Nonconvex Matrix Completion: Local Minima Analysis and Applications in Memory-efficient Kernel PCA*](https://jmlr.org/papers/volume20/17-776/17-776.pdf), Journal of Machine Learning Research 20 (2019), §1, p. 1 and equation (3) with the following paragraph, p. 7 (optimality of spectral truncation, including ties).
