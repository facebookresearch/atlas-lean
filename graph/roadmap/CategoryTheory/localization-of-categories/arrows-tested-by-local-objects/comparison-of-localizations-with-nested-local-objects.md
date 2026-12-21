# Comparison of localizations with nested local objects

Let $P$ and $Q$ be properties of objects of a category $\mathcal C$ such that $Q(Z)$ implies $P(Z)$ for every object $Z$. For each $R\in\{P,Q\}$ let $L_R$ be an endofunctor of $\mathcal C$ with a natural transformation $\eta^R:\mathrm{Id}_{\mathcal C}\Rightarrow L_R$. Suppose that for every object $X$:

- $R(L_R X)$ holds.
- The arrow $\eta^R_X$ is local for $R$: for every $Z$ satisfying $R$, precomposition with $\eta^R_X$ is a bijection from $\operatorname{Hom}(L_R X,Z)$ to $\operatorname{Hom}(X,Z)$.

There is a unique natural transformation $\alpha:L_P\Rightarrow L_Q$ such that for every $X$,

$$
\alpha_X\circ\eta^P_X=\eta^Q_X.
$$

## Depends on

- [Category](../../categories-and-functors/category.md)
- [A predicate on objects](../../morphism-and-object-properties/object-properties/definition.md)
- [Functor](../../categories-and-functors/functor.md)
- [Identity functor](../../categories-and-functors/functors-and-their-composition/identity-functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Arrows tested by local objects](statement.md)

## Proof depends on

- [Isomorphisms between objects: definition](../../categories-and-functors/isomorphisms-equivalences-and-transport/isomorphisms-between-objects/statement.md)
- [Local arrows between test objects are isomorphisms](local-arrows-between-test-objects.md)

## Expansion

- Invertibility of $L_Q(\eta^P_X)$ for nested classes of local objects.

## Sources

- The comparison is derived here. Mathlib, [`CategoryTheory.ObjectProperty.isLocal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Bousfield.lean#L54-L55), supplies only the definition of a local arrow.
