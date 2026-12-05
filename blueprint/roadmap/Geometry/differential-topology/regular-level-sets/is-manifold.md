# Regular level sets are manifolds

Let `f : E → F` be `Cⁿ` (`1 ≤ n`) on an open set `U`
containing `f ⁻¹' {y}`, with surjective derivative at every point of `f ⁻¹' {y}`, and let `H` be
a finite-dimensional normed space with `dim H + dim F = dim E` (with `E` finite-dimensional and `F`
complete, over `𝕜 = ℝ` or `ℂ`). Then, with the charts of
`RegularLevelSet.chartedSpace`, the level set `f ⁻¹' {y}` is a `Cⁿ` manifold modelled on `H`.

## Notes

Regularity of a level set and nondegeneracy of its induced metric are different conditions. Let $S=f^{-1}(c)$ be a regular level of a smooth real-valued function on a finite-dimensional pseudo-Riemannian manifold $(M,g)$ of signature $(r,s)$, counting negative directions first. At $x\in S$, let $n$ be the unique vector satisfying $g_x(n,\cdot)=df_x$. Then $n\ne0$ and $T_xS=\ker df_x=n^\perp$. The annihilator of this hyperplane is spanned by $df_x$; hence $(T_xS)^\perp=\mathbb R n$ and the radical of the restricted form is $T_xS\cap\mathbb R n$. If $g_x(n,n)=0$, the entire normal line lies **in** the tangent hyperplane and is exactly its radical. Otherwise $T_xM=\mathbb R n\mathbin{\perp\!\oplus}T_xS$: the restricted form is nondegenerate, of signature $(r-1,s)$ for a negative normal and $(r,s-1)$ for a positive normal. The pullback tensor is smooth; where the normal stays non-null its sign is locally constant. The criterion does not depend on the choice of defining function, since a different regular defining covector for the same hypersurface is a nonzero scalar multiple at the point.

For example, in $\mathbb R^{p+1}\times\mathbb R^q$ put $Q(x,y)=-\lVert x\rVert^2+\lVert y\rVert^2$ and let $B$ be its polar bilinear form, normalised by $B(v,v)=Q(v)$. At $Q(v)=-1$, $dQ_v(w)=2B(v,w)$ and $dQ_v(v)=-2$. Thus the entire quadric is regular with negative normal $2v$; its tangent metric has $p$ negative and $q$ positive directions. Every $A\in O(p+1,q)$ preserves $Q$ and $B$, takes $v^\perp$ onto $(Av)^\perp$, and has tangent map $w\mapsto Aw$. Its restriction is an isometry even if it exchanges components. In contrast, the punctured zero cone of an indefinite $B$ is also regular, but there the radial line is tangent and is exactly the radical. The vertex is not part of this comparison.

## References for the normal-line criterion

- Frédéric Paulin, [*Groupes et géométries*, §3.1, pp. 237–241](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=239): induced tensors and their possible degeneracy, signature convention, and the positive and negative quadrics. The book indexes the quadrics by dimension and index; the [Orsay M2 AAG 2026–27, Sheet 7, Ex. 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/td7-26.pdf#page=1) indexes the negative quadric by index and coindex.
- The fibrewise algebra is the orthogonal-complement argument: see [Mathlib, `BilinearForm/Orthogonal`, non-isotropic line and its complement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean#L127-L150), [double orthogonal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean#L240-L252) and [nondegeneracy of the restriction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean#L319-L326).
