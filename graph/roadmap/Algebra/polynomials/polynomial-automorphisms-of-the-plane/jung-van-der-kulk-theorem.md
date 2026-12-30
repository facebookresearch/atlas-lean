# Jung–van der Kulk theorem

Let $K$ be a field. Consider pairs $f=(f_1,f_2)$ of formal polynomials in $K[x,y]$, with the [composition](../polynomial-maps-between-affine-spaces/comp.md) $f\circ g=(f_1(g_1,g_2),f_2(g_1,g_2))$ by substitution and the identity $(x,y)$. Two pairs are equal if their components are equal in $K[x,y]$; for a finite field this is more than the equality of the maps $K^2\to K^2$ that they define. Let $G(K)$ be the group of the pairs that have a two-sided inverse of the same kind. A pair is written as $(x,y)\mapsto(f_1,f_2)$. The group $G(K)$ has the subgroups

- $A(K)$ of the affine maps $z\mapsto Mz+b$ with $M\in\mathrm{GL}_2(K)$ and $b\in K^2$;
- $E(K)$ of the elementary triangular maps $(x,y)\mapsto(\alpha x+p(y),\beta y+\eta)$ with $\alpha,\beta\in K^\times$, $\eta\in K$ and $p\in K[y]$.

Then $G(K)$ is the amalgamated free product of $A(K)$ and $E(K)$ over their intersection $B(K)=A(K)\cap E(K)$: the inclusions induce an isomorphism

$$
A(K)*_{B(K)}E(K)\longrightarrow G(K).
$$

So $G(K)$ acts without inversions on the [tree of this amalgam](../../../Geometry/geometric-group-theory/bass-serre-theory/amalgam-tree-characterization.md), whose vertices are the cosets $uA(K)$ and $uE(K)$ and whose edges are the cosets $uB(K)$, which join $uA(K)$ and $uE(K)$. An element of $G(K)$ fixes a vertex of the tree if and only if it is conjugate in $G(K)$ to an affine map or to an elementary triangular map.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Regular functions](../polynomial-maps-between-affine-spaces/regular-function.md), for pairs of formal polynomials
- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md), for composition by substitution
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Amalgamated free product (pushout of groups)](../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)
- [Bass–Serre tree characterization of amalgamated free products](../../../Geometry/geometric-group-theory/bass-serre-theory/amalgam-tree-characterization.md)

## Proof depends on

- [Bass–Serre tree characterization of amalgamated free products](../../../Geometry/geometric-group-theory/bass-serre-theory/amalgam-tree-characterization.md), for the last paragraph

## Expansion

First compare the statement with the cited articles; Drensky and Yu let automorphisms act on polynomials, which reverses the order of a composition, and an anti-isomorphism does not change the statement. A good expansion separates the generation of $G(K)$ by the two subgroups, through the reduction of the degrees of a pair, and the fact that a reduced product of positive length is not the identity, through the [product formula for the degree](counting-plane-polynomial-automorphisms-by-degre/normalized-triangular-factors.md).

## Sources

- W. van der Kulk, *On polynomial rings in two variables*, Nieuw Archief voor Wiskunde (3) 1 (1953), 33–41 (not read; unverified).
- H. W. E. Jung, *Über ganze birationale Transformationen der Ebene*, Journal für die reine und angewandte Mathematik 184 (1942), 161–174, [doi:10.1515/crll.1942.184.161](https://doi.org/10.1515/crll.1942.184.161), for characteristic zero (not read; unverified).
- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), pp. 1–2, where the theorem is recalled. Published in *Journal of Algebra* 321 (2009), 292–302.
