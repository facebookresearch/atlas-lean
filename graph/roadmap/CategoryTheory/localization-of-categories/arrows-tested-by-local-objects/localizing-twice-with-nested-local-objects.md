# Localizing twice with nested local objects

Let $P$ and $Q$ be properties of objects of a category $\mathcal C$ such that $Q(Z)$ implies $P(Z)$ for every object $Z$. For each $R\in\{P,Q\}$ let $L_R$ be an endofunctor of $\mathcal C$ with a natural transformation $\eta^R:\mathrm{Id}_{\mathcal C}\Rightarrow L_R$. Suppose that for every object $X$ the object $L_RX$ satisfies $R$ and the arrow $\eta^R_X:X\to L_RX$ is [local for $R$](statement.md). Let $\alpha:L_P\Rightarrow L_Q$ be the [comparison](comparison-of-localizations-with-nested-local-objects.md), so $\alpha_X\circ\eta^P_X=\eta^Q_X$. For every object $X$:

1. $L_Q(\eta^P_X):L_QX\to L_QL_PX$ is an isomorphism.
2. $\eta^P_{L_QX}:L_QX\to L_PL_QX$ is an isomorphism.
3. The arrow $\alpha_X:L_PX\to L_QX$ is local for $Q$, and $\alpha_X=L_Q(\eta^P_X)^{-1}\circ\eta^Q_{L_PX}$. In particular $\alpha_X$ is an isomorphism if and only if $\eta^Q_{L_PX}$ is one, and this holds if $L_PX$ satisfies $Q$.

So applying both localizations to $X$, in either order, gives $L_QX$ up to these isomorphisms.

## Depends on

- [Category](../../categories-and-functors/category.md)
- [Identity functor](../../categories-and-functors/functors-and-their-composition/identity-functor.md)
- [Functor](../../categories-and-functors/functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Isomorphisms between objects: definition](../../categories-and-functors/isomorphisms-equivalences-and-transport/isomorphisms-between-objects/statement.md)
- [A predicate on objects](../../morphism-and-object-properties/object-properties/definition.md)
- [Arrows tested by local objects](statement.md)
- [Comparison of localizations with nested local objects](comparison-of-localizations-with-nested-local-objects.md)

## Proof depends on

- [Local arrows between test objects are isomorphisms](local-arrows-between-test-objects.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), as two of the maps $v$, $w$ and $v\circ w$ being bijective makes the third one bijective

## Expansion

Source check: find the places in the book cited below that treat reflective subcategories and the composition of adjunctions, compare the three items with them, and add the exact locators.

## Sources

- Emily Riehl, *Category Theory in Context*, Dover Publications, 2016, §§4.1–4.5: background, for adjunctions. The book is not cited for the three items above, which concern pairs $(L_R,\eta^R)$ and local arrows.
- The three items are derived here. Mathlib, [`CategoryTheory.ObjectProperty.isLocal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Bousfield.lean#L54-L55), supplies only the definition of a local arrow.
