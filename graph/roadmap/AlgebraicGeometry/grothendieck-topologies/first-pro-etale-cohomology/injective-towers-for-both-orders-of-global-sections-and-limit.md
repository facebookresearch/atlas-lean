# Injective towers for both orders of global sections and limit

Let $\mathcal C$ be a site. Work in a universe in which its objects and arrows form sets.
Let $\mathcal A$ be its category of abelian sheaves and
$\mathrm{Ab}$ the category of abelian groups. Write $\operatorname{Tow}(\mathcal A)$ for the
category of inverse systems $F_1\leftarrow F_2\leftarrow\cdots$ in $\mathcal A$, and similarly
for $\mathrm{Ab}$. Let $\Gamma$ denote global sections and $\Gamma^{\mathbb N}$ the functor
that applies $\Gamma$ to each term and transition map.

If $I$ is injective in $\operatorname{Tow}(\mathcal A)$, then each $I_m$ for $m\ge 1$ and
the sheaf limit $\varprojlim_{\mathcal A} I$ are injective in $\mathcal A$, and
$\Gamma^{\mathbb N} I$ is injective in $\operatorname{Tow}(\mathrm{Ab})$.

In particular, let $F\to I^\bullet$ be an injective resolution in the tower category.
Then $\varprojlim_{\mathcal A} I^\bullet$ and $\Gamma^{\mathbb N} I^\bullet$ are bounded-below
complexes of injectives representing $R\varprojlim_{\mathcal A} F$ and
$R\Gamma^{\mathbb N}(F)$, respectively. Here $R$ denotes the total right derived functor.

## Depends on

- [The abelian structure on a category of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Global sections as a right adjoint](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/global-sections-as-a-right-adjoint/statement.md)
- [Injective objects by extension](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-objects-by-extension/statement.md) and [injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [The total bounded-below right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/the-total-bounded-below-right-derived-functor/statement.md)

## Proof depends on

- [Grothendieck abelian categories have enough injectives](../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md) for abelian sheaves
- [Enough injectives for inverse sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-sequential.md) for resolutions in the tower category
- [Right adjoints preserve limits](../../../CategoryTheory/adjunctions-and-kan-extensions/right-adjoints-preserve-limits.md) for left exactness

## Sources

- The result is derived here. The definition of continuous étale cohomology is that of U. Jannsen,
  *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §3, p. 216 (not read; unverified).
