# Equiangular tight frames and Gerzon's upper bound

The number $m$ of equiangular unit vectors in $\mathbb{R}^d$ cannot exceed $d(d+1)/2$ (or $d^2$ in $\mathbb{C}^d$), bounding the maximum number of features that can realize optimal Welch-bound superposition.

Let $d \ge 1$ and $m \ge 2$ be integers, and let $d_1, \dots, d_m$ be unit vectors in $\mathbb{K}^d$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) that are **equiangular**: there exists $\alpha \in [0, 1)$ such that $|\langle d_i, d_j \rangle| = \alpha$ for all $1 \le i < j \le m$.

Then **Gerzon's bound** holds:

1. Over $\mathbb{K} = \mathbb{R}$, $m \le \frac{d(d + 1)}{2}$.
2. Over $\mathbb{K} = \mathbb{C}$, $m \le d^2$.

In particular, an equiangular tight frame (ETF) attaining the Welch bound $\mu(D) = \sqrt{\frac{m - d}{d(m - 1)}}$ can exist only when $m \le \frac{d(d + 1)}{2}$ in $\mathbb{R}^d$ (or $m \le d^2$ in $\mathbb{C}^d$); beyond this quadratic threshold, any frame of $m$ unit vectors in $\mathbb{R}^d$ must have strictly larger mutual coherence than the Welch bound.

**Proof outline.** Consider the rank-one orthogonal projections $P_j = d_j d_j^*$ in the real vector space of self-adjoint $d \times d$ matrices (dimension $d(d+1)/2$ over $\mathbb{R}$, $d^2$ over $\mathbb{C}$) equipped with the Hilbert–Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}} = \operatorname{tr}(A B)$. Their Gram matrix has diagonal entries $1$ and off-diagonal entries $\alpha^2 < 1$, namely $(1 - \alpha^2) I_m + \alpha^2 \mathbf{1}\mathbf{1}^\top \succ 0$, so $P_1, \dots, P_m$ are linearly independent.

## Depends on

- [Welch lower bound on mutual coherence](welch-lower-bound-on-mutual-coherence.md)

## Proof depends on

- [Welch lower bound on mutual coherence](welch-lower-bound-on-mutual-coherence.md)

## Sources

- P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, Journal of Algebra 24(3) (1973), 494–512, Theorem 3.5. <https://doi.org/10.1016/0021-8693(73)90123-3>
- T. Strohmer and R. W. Heath Jr., *Grassmannian frames with applications to coding and communication*, Applied and Computational Harmonic Analysis 14(3) (2003), 257–275, Theorem 2.3. <https://doi.org/10.1016/S1063-5203(03)00023-X>
