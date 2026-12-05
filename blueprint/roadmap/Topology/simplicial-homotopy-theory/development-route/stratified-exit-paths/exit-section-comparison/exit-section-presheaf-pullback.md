# The comparison of section presheaves under pullback

Let $f:X'\to X$ be a continuous map over $P$ of paracompact Hausdorff poset-stratified spaces. For a left fibration $M\to S_X$, set $M'=S_{X'}\times_{S_X} M$, where $S_X=\operatorname{Sing}_P(X)$ and similarly for $X'$. There is a natural map of presheaves on $\mathcal B(X)$

$$\Psi_X(M)\longrightarrow[U\longmapsto \Psi_{X'}(M')(f^{-1}U)].$$

It is defined on the stated fibrant-cofibrant objects and is natural in $M$ as well as in the open. It is not claimed to be an equivalence for general $f$.

## Depends on

- [The exit-path section presheaf](exit-section-presheaf.md)

## Proof

An inverse image of an open $F_\sigma$ is open $F_\sigma$, and pullback preserves left fibrations by their lifting property. For each $U$ and in each simplicial degree, precompose a section with the stratified singular map $\operatorname{Sing}_P(f^{-1}U)\to\operatorname{Sing}_P(U)$, times the identity simplex. Its projection to $S_X$ factors through the given map to $S_{X'}$, so it gives a unique map to the displayed strict pullback $M'$. Compositions of inclusions of opens and of maps of left fibrations commute with both operations. This is the pointwise comparison prior to applying the sheaf inverse-image adjunction.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, the construction immediately after Remark A.9.7, pp. 1458–1459. The formula on opens is the one used before passing to its adjoint natural transformation.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, §2.1.2 and Proposition 2.1.4.10 for left fibrations and the slice pullback.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, Recollection 1.2.6 and Remark 1.2.9, for the actual functorial stratified singular simplicial set and the parameter simplices. Together with HTT Proposition 2.1.4.10, these give the literal precomposition and strict base change used here.
