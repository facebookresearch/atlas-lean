# The diagonal fiber of a finite tower shift

Let $p$ be prime, let $X$ be a genuine $p$-cyclotomic spectrum with bounded-below underlying Prüfer spectrum $Y=UX$, and let $n\ge 1$. In the finite-stage calculation of genuine TC, put $A_j=Y^{hC_{p^j}}$ and $B_j=(Y^{tC_p})^{hC_{p^j}}$, with $C_{p^0}=1$. For $B_j$ the action is the residual action transported along the $p$th-power isomorphism $C_{p^\infty}/C_p\cong C_{p^\infty}$; at level $j$ the subgroup corresponds to $C_{p^{j+1}}/C_p$.

For $D=A$, $m=n$, and for $D=B$, $m=n-1$, the horizontal difference $d_D=R_D-F_D$ goes from $\prod_{j=0}^m D_j$ to $\prod_{j=0}^{m-1}D_j$. The $j$th coordinate of $R_D$ is the projection to $D_j$ and that of $F_D$ is projection to $D_{j+1}$ followed by restriction $D_{j+1}\to D_j$. In descending factor order $R_D$ forgets the first factor; $F_D$ forgets the last factor and restricts the remaining ones. Each horizontal fiber is $D_m$ via the map whose $j$th component is the composite restriction from $D_m$ to $D_j$, with identity at $j=m$. At $n=1$ the lower difference is $B_0\to 0$ and its fiber is $B_0$.

## Proof sketch

The restrictions form the compatible diagonal cone. In either finite product, the change of coordinates replacing every nonfinal coordinate in ascending order by its difference with the next restricted coordinate, and leaving the final coordinate fixed, is invertible: recover the original coordinates successively starting at the final coordinate. The difference becomes projection to the nonfinal coordinates. This yields the upper fiber $A_n$ and lower fiber $B_{n-1}$ in the two-product calculation.

## Depends on

- [The category of spectra](../../../spectra.md)
- [Genuine $p$-cyclotomic spectra](../genuine-cyclotomic-models/genuine-p-cyclotomic-spectrum.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Expansion

Construct the comparison on the two specific finite towers of homotopy fixed points in the genuine TC calculation. Check the compatible restriction diagonals against the two horizontal difference maps, including the empty lower target product at $n=1$.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Definition II.3.1 for transport by the $p$th-power isomorphism; pp. 265–266, proof of Theorem II.4.10, for the two horizontal differences and their diagonal fibers.
