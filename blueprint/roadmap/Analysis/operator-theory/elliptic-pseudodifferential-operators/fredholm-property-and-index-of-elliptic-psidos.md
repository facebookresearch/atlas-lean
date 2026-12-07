# Fredholm property and index stability of elliptic pseudodifferential operators

Every elliptic classical pseudodifferential operator $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$ on a compact smooth manifold $M$ without boundary is Fredholm from $H^s(M; E)$ to $H^{s - m}(M; F)$ for every $s \in \mathbb{R}$, with smooth finite-dimensional kernel and index depending only on the homotopy class of its principal symbol.

**Theorem.** Let $M$ be a closed (compact, without boundary) smooth manifold equipped with a smooth positive density, let $E, F \to M$ be smooth Hermitian vector bundles (defining the formal $L^2$-adjoint $P^*$), and let $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$ be elliptic.

1. **Fredholmness and regularity of kernel.** For every $s \in \mathbb{R}$, $P \colon H^s(M; E) \to H^{s - m}(M; F)$ is a Fredholm operator: its range is closed, and $\ker P$ and $\operatorname{coker} P \cong \ker P^*$ are finite-dimensional subspaces consisting of smooth sections ($\ker P \subset C^\infty(M; E)$, $\ker P^* \subset C^\infty(M; F)$), independent of $s$.
2. **Order-independent Fredholm index.** The analytic index

    $$
    \operatorname{ind}(P) = \dim_{\mathbb{C}} \ker P - \dim_{\mathbb{C}} \ker P^* \in \mathbb{Z}
    $$

is independent of $s$, invariant under perturbations by operators in $\Psi^{m'}_{\mathrm{cl}}(M; E, F)$ with $m' < m$, and depends only on the homotopy class of the invertible principal symbol $\sigma_m(P) \colon \pi^* E|_{S^*M} \xrightarrow{\sim} \pi^* F|_{S^*M}$ over the cosphere bundle $S^*M$.

## Depends on

- [Smoothing operators and global elliptic parametrices on compact manifolds](smoothing-operators-and-global-elliptic-parametrix-on-compact-manifolds.md)
- [Atkinson's compact-parametrix characterization](../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Fredholm index is constant along a path continuous on $[0, 1]$](../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-on-icc.md)

## Proof depends on

- [Smoothing operators and global elliptic parametrices on compact manifolds](smoothing-operators-and-global-elliptic-parametrix-on-compact-manifolds.md)
- [Elliptic Sobolev regularity and a priori estimates](global-elliptic-sobolev-regularity.md)
- [Atkinson's compact-parametrix characterization](../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Fredholm index is constant along a path continuous on $[0, 1]$](../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-on-icc.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 19.2.1 and Proposition 19.2.2, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
