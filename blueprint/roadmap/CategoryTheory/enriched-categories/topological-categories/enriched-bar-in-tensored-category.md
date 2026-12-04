# The enriched bar in a tensored topological category

Let $\mathcal C$ be a $u$-small category enriched in $\mathsf{CG}_u$ and $\mathcal M$ a cocomplete tensored topological category. For continuous enriched functors $F:\mathcal C\to\mathcal M$ and $G:\mathcal C^{\mathrm{op}}\to\mathsf{CG}_u$, define

$$
B_n(G,\mathcal C,F)=\coprod_{c_0,\ldots,c_n}
\bigl(G(c_n)\times_k\mathcal C(c_{n-1},c_n)\times_k\cdots\times_k\mathcal C(c_0,c_1)\bigr)\odot F(c_0).
$$

The faces use the $F$- and $G$-actions and composition in $\mathcal C$; degeneracies insert its identity maps. Realization with the standard topological simplices is the enriched bar $B(G,\mathcal C,F)$.

## Proof sketch

The enriched tensor adjunction turns the functor's map on hom-spaces into the continuous action $\mathcal C(c,c')\odot F(c)\to F(c')$. The tensor associativity identifications place the factors in the displayed order. The enriched composition and action laws prove the simplicial identities on each summand. Coproducts assemble the operators, and the standard-simplex coend gives realization.

## Depends on

- [Compactly generated enriched category](compactly-generated-enriched-category.md)
- [Tensored cotensored topological category](tensored-cotensored-topological-category.md)
- [Compactly generated simplicial realization](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-simplicial-realization.md)

## Proof depends on

- [Compactly generated product preserves colimits](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-product-preserves-colimits.md)

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked source](https://emilyriehl.github.io/files/cathtpy.pdf), Definition 9.1.1 and face-map construction, pp. 109–110; Definition 9.1.5, p. 111.
