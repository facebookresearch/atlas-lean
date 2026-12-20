# Types as sheaves for the canonical topology

Fix a universe $u$. On the category of types in $u$, use the topology in which a sieve on $X$ covers precisely if it contains every map from the singleton type into $X$. The category of types in $u$ is equivalent to the category of sheaves of $u$-small types for this topology. The forward functor sends a type $A$ to the sheaf represented by $A$; the inverse evaluates a sheaf at the singleton.

## Idea

The inverse evaluates a sheaf at the singleton. The singleton probes of X then identify its sections over X with functions from X into that single value.

## Statements

- [Types as sheaves for the canonical topology](statement.md) — `CategoryTheory.typeEquiv`.

## In Mathlib

- [The singleton-probe topology used in the equivalence is the canonical topology — `CategoryTheory.typesGrothendieckTopology_eq_canonical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Types.lean#L191 "CategoryTheory.typesGrothendieckTopology_eq_canonical")
