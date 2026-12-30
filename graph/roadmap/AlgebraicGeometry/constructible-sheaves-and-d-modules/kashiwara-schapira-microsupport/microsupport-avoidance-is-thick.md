# Microsupport avoidance defines a thick subcategory

Let $X$ be a smooth real manifold, $\mathbf{k}$ a commutative ring with identity and finite global dimension, and $\Omega\subseteq T^*X$ any subset. Write $D=D^b(\mathbf{k}_X)$ for the bounded derived category of sheaves of $\mathbf{k}$-modules on $X$.

The full subcategory of $D$ on the objects $F$ with $\operatorname{SS}(F)\cap\Omega=\varnothing$ is thick. It contains the zero object, is closed under isomorphisms, all integer shifts and retracts, and contains the third object of a distinguished triangle whenever it contains the other two.

Here $F$ is a retract of $G$ if there are arrows $F\to G\to F$ with composite $1_F$. In fact every such retract satisfies $\operatorname{SS}(F)\subseteq\operatorname{SS}(G)$.

## Depends on

- [Global dimension of a ring](../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [The pretriangulated axioms](../../../CategoryTheory/triangulated-categories/pretriangulated-structures/the-pretriangulated-axioms.md)

## Proof depends on

- [Conic closedness, base support, and triangle inequality for microsupport](microsupport-conic-closedness-and-triangle-inequality.md)

## Expansion

Show that applying each local cohomology test to a retraction gives a retraction in the derived category of modules. Deduce the microsupport inclusion by comparing the open sets of vanishing tests.

## Sources

Derived here from the local cohomology tests for microsupport. For the localization, see Stéphane Guillermou and Pierre Schapira, *Microlocal theory of sheaves and Tamarkin’s non displaceability theorem*, arXiv:1106.1576v2, §1, Localization, pp. 14–15.
