# Identification of finite mixtures of dynamic discrete choices from three periods

In the [baseline finite mixture model](baseline-finite-mixture-model.md) with $T \ge 3$:

**Theorem.**

1. If there are $\xi_1, \dots, \xi_{M-1} \in X$ such that $L$ is nonsingular, and $k \in X$ such that $\lambda^{*m}_k > 0$ for all $m$ and $\lambda^{*m}_k \ne \lambda^{*n}_k$ for all $m \ne n$, then $\{\pi_m, \{\lambda^{*m}_\xi, \lambda^m_\xi\}_{\xi \in X}\}_{m=1}^M$ is uniquely determined, up to a permutation of the types, by

    $$
    \{\tilde P(\{a_t, x_t\}_{t=1}^3) : \{a_t, x_t\}_{t=1}^3 \in (A \times X)^3\}.
    $$

2. The same conclusion holds if there are $\xi_1, \dots, \xi_{M-1}$ and $k$ such that $\mathbf{P}$ is of full rank and all eigenvalues of $\mathbf{P}^{-1}\mathbf{P}_k$ are distinct.

The proof is constructive: $\mathbf{P} = L'VL$ and $\mathbf{P}_k = L'D_kVL$, so $\mathbf{P}^{-1}\mathbf{P}_k = L^{-1}D_kL$; its eigenvalues are the $\lambda^{*m}_k$ and its eigenvectors give $L$, after which $V$ and the remaining choice probabilities follow. Variation in the covariate across periods supplies the many restrictions that make three periods enough, where finite mixtures without covariates need far longer panels.

## Depends on

- [Baseline finite mixture model of dynamic discrete choices](baseline-finite-mixture-model.md)

## Proof depends on

No page prerequisites beyond those under Depends on; the source's proof (Appendix) is elementary linear algebra, reproduced here. Since $\mathbf{P} = L'VL$ and $\mathbf{P}_k = L'VD_kL$ with $L$ nonsingular and $V$ positive diagonal, $A_k = \mathbf{P}^{-1}\mathbf{P}_k = L^{-1}D_kL$. If $A_k v = \mu v$ with $v \ne 0$, then $D_k(Lv) = \mu(Lv)$; as $D_k$ is diagonal with distinct entries, $\mu$ is some $\lambda^{*m}_k$ and $Lv$ is a multiple of the $m$-th unit vector. So the eigenvalues of $A_k$ are the $\lambda^{*m}_k$ and its eigenvectors are the columns of $L^{-1}$ up to scale, i.e. $L^{-1}K$ for an unknown diagonal $K$. The first row of $\mathbf{P}L^{-1}K = L'VK$ gives $VK$, because the first row of $L'$ is all ones; then $L' = (\mathbf{P}L^{-1}K)(VK)^{-1}$, $V$ is the first column of $(L')^{-1}\mathbf{P} = VL$, and the remaining $\lambda^{*m}_\zeta, \lambda^m_\zeta$ follow from $D_\zeta = (L'V)^{-1}\mathbf{P}_\zeta L^{-1}$ and the analogous $2 \times M$ systems. The second part follows because full rank of $\mathbf{P} = L'VL$ forces $L$ to be nonsingular, and the eigenvalues of $\mathbf{P}^{-1}\mathbf{P}_k$ are again the $\lambda^{*m}_k$.

## Sources

- H. Kasahara and K. Shimotsu, "Nonparametric identification of finite mixture models of dynamic discrete choices", *Econometrica* 77(1):135–175, 2009, <https://doi.org/10.3982/ECTA6763>: Section 2.1, Proposition 1, Corollary 1 and Remark 2, with the proofs in the Appendix (not reread in full).
