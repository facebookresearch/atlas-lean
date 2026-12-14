# Smooth morphisms of categories cofibered in groupoids

Let $\mathcal{C}_\Lambda$ be the base category for predeformation categories, with base ring $\Lambda$, and let $\varphi \colon \mathcal{F} \to \mathcal{G}$ be a morphism of categories cofibered in groupoids over $\mathcal{C}_\Lambda$. For an object $A$ of $\mathcal{C}_\Lambda$, write $\mathcal{F}(A)$ and $\mathcal{G}(A)$ for the fiber categories, and write $\operatorname{Ob}$ for the objects of a category.

For a Noetherian ring $\Lambda$ and a finite ring map $\Lambda \to k$ with $k$ a field, the category $\mathcal{C}_\Lambda$ has objects pairs $(A,\rho)$, where $A$ is an Artinian local $\Lambda$-algebra and $\rho \colon A/\mathfrak{m}_A \to k$ is a $\Lambda$-algebra isomorphism, with $\mathfrak{m}_A$ the maximal ideal of $A$. Its morphisms $f \colon (B,\sigma) \to (A,\rho)$ are local $\Lambda$-algebra homomorphisms satisfying $\rho \circ \bar{f}=\sigma$, where $\bar{f} \colon B/\mathfrak{m}_B \to A/\mathfrak{m}_A$ is the induced residue-field map.

A **category cofibered in groupoids** over a category $\mathcal{C}$ is a category $\mathcal{F}$ with a functor $q \colon \mathcal{F} \to \mathcal{C}$ such that the induced functor on opposite categories $q^{\mathrm{opp}} \colon \mathcal{F}^{\mathrm{opp}} \to \mathcal{C}^{\mathrm{opp}}$ is fibered in groupoids.

The morphism $\varphi$ is **smooth** if, for every surjective ring map $B \to A$ in $\mathcal{C}_\Lambda$, every $y \in \operatorname{Ob}(\mathcal{G}(B))$, every $x \in \operatorname{Ob}(\mathcal{F}(A))$, and every arrow $v \colon y \to \varphi(x)$ over $B \to A$, there exist $x' \in \operatorname{Ob}(\mathcal{F}(B))$, an arrow $u \colon x' \to x$ over $B \to A$, and an arrow $w \colon \varphi(x') \to y$ over $\operatorname{id}_B$ such that

$$
v \circ w = \varphi(u).
$$

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)

## Expansion

Proof steps:

- Define the category of Artinian local base algebras with fixed residue field, including its morphisms.
- Define categories cofibered in groupoids and their morphisms.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06HG](https://stacks.math.columbia.edu/tag/06HG).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06GC](https://stacks.math.columbia.edu/tag/06GC).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06GJ](https://stacks.math.columbia.edu/tag/06GJ).
