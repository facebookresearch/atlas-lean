# Categories with finite limits

A category $\mathcal C$ **has finite limits** if every functor $F:J\to\mathcal C$ from a finite
category $J$ has a limit. Here finite means that the objects and morphisms of the indexing category
are finite, not merely that there are finitely many objects.

Mathlib's `HasFiniteLimits` is a proposition-valued class: its field requires `HasLimitsOfShape J C`
for every `J : Type` with a `SmallCategory` structure and a `FinCategory` instance. It asserts
existence, not a particular choice of limiting cones. The object and morphism universes of
$\mathcal C$ are independent; equivalent finite indexing categories at other universes yield the
same finite-limit property.

In particular this includes the empty diagram, so there is a terminal object, as well as finite
products and equalizers.

## Sources

- Mathlib, [`CategoryTheory.Limits.HasFiniteLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/FiniteLimits.lean#L42 "CategoryTheory.Limits.HasFiniteLimits"),
  `Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits`, at the pinned revision; lines 47–50 give the
  transport to finite indexing categories in other universes.
