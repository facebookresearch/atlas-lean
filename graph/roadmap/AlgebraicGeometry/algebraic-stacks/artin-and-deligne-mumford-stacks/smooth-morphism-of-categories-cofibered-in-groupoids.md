# Smooth morphisms of categories cofibered in groupoids

Let $\mathcal{C}_\Lambda$ be the base category for predeformation categories, with base ring $\Lambda$, and let $\varphi \colon \mathcal{F} \to \mathcal{G}$ be a morphism of categories cofibered in groupoids over $\mathcal{C}_\Lambda$. For an object $A$ of $\mathcal{C}_\Lambda$, write $\mathcal{F}(A)$ and $\mathcal{G}(A)$ for the fiber categories, and write $\operatorname{Ob}$ for the objects of a category.

The morphism $\varphi$ is **smooth** if, for every surjective ring map $B \to A$ in $\mathcal{C}_\Lambda$, every $y \in \operatorname{Ob}(\mathcal{G}(B))$, every $x \in \operatorname{Ob}(\mathcal{F}(A))$, and every arrow $v \colon y \to \varphi(x)$ over $B \to A$, there exist $x' \in \operatorname{Ob}(\mathcal{F}(B))$, an arrow $u \colon x' \to x$ over $B \to A$, and an arrow $w \colon \varphi(x') \to y$ over $\operatorname{id}_B$ such that

$$
v \circ w = \varphi(u).
$$

This definition applies in particular to morphisms of predeformation categories.

## Depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)

## Expansion

Open steps:

- Define the category of Artinian local base algebras with fixed residue field, including its morphisms.
- Define categories cofibered in groupoids and their morphisms.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06HG](https://stacks.math.columbia.edu/tag/06HG).
