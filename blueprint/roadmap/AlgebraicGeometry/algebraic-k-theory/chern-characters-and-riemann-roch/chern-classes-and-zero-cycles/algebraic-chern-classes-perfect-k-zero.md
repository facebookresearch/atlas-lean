# Algebraic Chern classes on perfect $K_0$

Let $X$ be a scheme locally of finite type over a field, with quasi-compact irreducible components; in particular this applies to a finite-type $X$. Write $K_0(X)$ for the Grothendieck group of perfect complexes and $A^i(X)$ for operational Chow cohomology. Total Chern class is the map

$$
c:K_0(X)\longrightarrow 1+\prod_{i>0}A^i(X),\qquad \alpha\longmapsto 1+c_1(\alpha)+c_2(\alpha)+\cdots,
$$

from addition to multiplication of degreewise formal series. It restricts to the ordinary vector-bundle Chern classes for bundles placed in degree zero. For smooth, pure-dimensional $X$ of dimension $d$, the Chow class denoted by $c_i(\alpha)$ is the cap of the operational class with the fundamental cycle $[X]$, in $\mathrm{CH}_{d-i}(X)=\mathrm{CH}^i(X)$.

## Construction

For a bounded complex $E^\bullet$ of vector bundles, the total class is the alternating product $\prod_j c(E^j)^{(-1)^j}$, with the inverses taken degreewise. The perfect-complex construction uses a pullback to an envelope where a locally bounded resolution by vector bundles exists and descends the corresponding operational classes. The Whitney formula and its extension to exact triangles give multiplicativity for addition in $K_0(X)$. Applying the resulting operations to the fundamental cycle gives the ordinary Chow classes used in the closed-point formula.

## Depends on

- [Nonconnective K-theory of perfect complexes on a scheme](../../perfect-complexes-and-descent/perfect-complex-k-theory.md)
- [Ordinary Chow groups](../../../intersection-theory/chow-groups/ordinary-chow-group.md)

## Sources

- The Stacks Project, [Chow Homology and Chern Classes, pinned revision](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/chow.tex#L13100-L13138), Tag 0FEU: the map on perfect $K_0(X)$, the quasi-compactness hypothesis, and agreement with the bundle construction.
- The Stacks Project, [existence of perfect Chern classes, pinned revision](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/chow.tex#L9300-L9354), Tag 0GUE; [multiplicativity for exact triangles, pinned revision](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/chow.tex#L9427), Tag 0F9F; and [Whitney product for bundles, pinned revision](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/chow.tex#L7965-L7985), Tag 02UI.
