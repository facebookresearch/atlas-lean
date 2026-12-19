# Finite-sample bounds for spectral contrastive learning

How does minimizing the loss on a sample of natural inputs control the population loss and the error of a linear probe? The two steps in §4 of HaoChen et al. concern estimation of the loss and the effect of excess loss on classification, respectively.

Write $r$ for the number of classes, $k$ for the feature dimension and $\gamma_i$ for the $i$-th largest eigenvalue of the normalized adjacency matrix, counted with multiplicity.

## Expansion

- Define the empirical objective with distinct sample indices in the negative term, and the maximum over samples of the empirical Rademacher complexity of the class of all feature coordinates.
- State the excess population loss bound of Theorem 4.1 with its uniform coordinate bound, sample size, confidence and constants.
- State the probe bound of Theorem 4.2 under recoverability and realizability for excess loss below $\epsilon$, keeping $k\ge 4r+2$, $\epsilon<\gamma_k^2$ and the gap $\gamma_{\lfloor 3k/4\rfloor}-\gamma_k$, and specify when this gap and $\rho_{\lfloor k/2\rfloor}$ are positive.
- Link the shared definition page of the linear probe error, once it is split from the population theorem, rather than the population guarantee.

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)
- [Population spectral contrastive loss](population-spectral-contrastive-loss.md)
- [Sparsest partition of the population augmentation graph](augmentation-graph-partition-conductance.md)
- [Ordered orthonormal eigenbasis of a symmetric matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenbasis.md)
- [Empirical Rademacher complexity](../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity.md)

## Proof depends on

- [Spectral contrastive loss as a matrix approximation objective](spectral-contrastive-matrix-approximation.md)
- [Global minimizers of the spectral contrastive loss](spectral-contrastive-minimizers.md)
- The concentration argument in §E.1 and the approximate minimization estimates in §§E.3–E.4 of the supplement.

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §4, empirical loss, complexity and Theorems 4.1 and 4.2, p. 8.
- HaoChen et al., [NeurIPS 2021 supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Supplemental.zip), `supp/main.pdf`, §E.1, pp. 24–26 and §§E.3–E.4, pp. 27–32.
