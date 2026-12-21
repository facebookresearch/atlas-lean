# Special categories and examples: a curriculum guide

Examples come first in any course, and they recur as test cases for every later definition. This guide collects the standard examples (sets, preorders, monoids, discrete and codiscrete categories), the categories of categories, groupoids and quivers, and concrete categories with their forgetful functors.

Each entry names the standard statement or definition, the canonical Atlas page when one exists, the pinned Mathlib declarations that state it, and where to read it. Mathlib links point to source lines at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Prerequisites

The definitions of category, functor and isomorphism from the [categories and functors guide](../../categories-and-functors/curriculum/README.md), and basic order theory (preorders, partial orders, monotone maps) and monoid and group theory.

## Reading order

1. [Basic examples](#basic-examples)
2. [Categories of structures](#categories-of-structures)

## Basic examples

- **The category of sets (types)** (undergraduate). Set is locally small but not small in its universe. Its monomorphisms are the injections, its epimorphisms the surjections and its isomorphisms the bijections.
  Mathlib: [`CategoryTheory.types`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Types/Basic.lean#L96 "CategoryTheory.types"), [`CategoryTheory.mono_iff_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Types/Basic.lean#L325 "CategoryTheory.mono_iff_injective"), [`CategoryTheory.epi_iff_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Types/Basic.lean#L351 "CategoryTheory.epi_iff_surjective"), [`CategoryTheory.isIso_iff_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Types/Basic.lean#L424 "CategoryTheory.isIso_iff_bijective").
  Reading: Riehl Ex. 1.1.3; Leinster Examples 1.1.3, Ex. 1.1.5, Ex. 5.1.30.
- **Preorders and posets as thin categories** (undergraduate). A preorder is exactly a category with at most one arrow between any two objects; monotone maps are functors.
  Mathlib: [`Preorder.smallCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Preorder.lean#L46 "Preorder.smallCategory"), [`CategoryTheory.homOfLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Preorder.lean#L64 "CategoryTheory.homOfLE"), [`CategoryTheory.leOfHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Preorder.lean#L80 "CategoryTheory.leOfHom"), [`Quiver.IsThin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Basic.lean#L84 "Quiver.IsThin").
  Reading: Riehl Exercise 1.3.ii; Leinster Examples 1.1.8.
- **Monoids and groups as one-object categories** (undergraduate). A monoid M gives a category BM with one object whose composite of x followed by y is y·x; a group gives a one-object groupoid; monoid homomorphisms M → N correspond bijectively to functors BM → BN.
  Atlas: [The one-object category of a monoid](../monoid-actions-and-one-object-categories/single-object-category.md).
  Mathlib: [`CategoryTheory.SingleObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SingleObj.lean#L52 "CategoryTheory.SingleObj"), [`CategoryTheory.SingleObj.mapHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SingleObj.lean#L115 "CategoryTheory.SingleObj.mapHom"), [`CategoryTheory.SingleObj.toEnd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SingleObj.lean#L102 "CategoryTheory.SingleObj.toEnd").
  Reading: Riehl Ex. 1.1.4(ii); Leinster Examples 1.1.8.
- **Discrete, codiscrete, empty and terminal categories** (undergraduate). A set gives a discrete category with only identities and a codiscrete category with one arrow between any two objects.
  Mathlib: [`CategoryTheory.Discrete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Discrete/Basic.lean#L55 "CategoryTheory.Discrete"), [`CategoryTheory.Codiscrete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/CodiscreteCategory.lean#L40 "CategoryTheory.Codiscrete").
  Reading: Riehl §1.1; Leinster Examples 1.1.8.

Exercises:

- Show that the monomorphisms of Set are exactly the injections and its epimorphisms exactly the surjections.
- Describe the functors between two preorders, and the natural transformations between them.
- Show that a functor between one-object categories built from monoids is the same as a monoid homomorphism.

## Categories of structures

- **Concrete categories and forgetful functors** (undergraduate). A concrete category is a category with a faithful functor to Set.
  Mathlib: [`CategoryTheory.ConcreteCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ConcreteCategory/Basic.lean#L61 "CategoryTheory.ConcreteCategory").
  Reading: Riehl Def. 1.6.18; Leinster §1.2.
- **Categories of categories, groupoids and quivers** (undergraduate). Small categories and functors form a category Cat; groupoids form Grpd; quivers (directed multigraphs) form Quiv.
  Mathlib: [`CategoryTheory.Cat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Cat.lean#L41 "CategoryTheory.Cat"), [`CategoryTheory.Grpd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid/Grpd/Basic.lean#L38 "CategoryTheory.Grpd"), [`CategoryTheory.Quiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Quiv.lean#L28 "CategoryTheory.Quiv").
  Reading: Riehl §1.7; Prop. 3.6.6; Leinster §1.2.
- **Finite categories and finite sets** (undergraduate). A finite category has finitely many objects and arrows; FintypeCat is the category of finite types.
  Mathlib: [`CategoryTheory.FinCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FinCategory/Basic.lean#L43 "CategoryTheory.FinCategory"), [`FintypeCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FintypeCat.lean#L34 "FintypeCat").
  Reading: Riehl §3.7; Leinster §3.2.
- **Categories of objects with a group or monoid action** (undergraduate). Objects V of C with a monoid homomorphism G → End V, and equivariant maps, form the category Action(C,G); it is equivalent to the functor category from the one-object category of G to C.
  Mathlib: [`Action`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Action/Basic.lean#L48 "Action"), [`Action.functorCategoryEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Action/Basic.lean#L238 "Action.functorCategoryEquivalence").
  Reading: Riehl Cor. 1.3.10; Leinster §1.2.
- **Categories of ordered sets** (undergraduate). Preorders (partial orders) with monotone maps form the categories Preord (PartOrd).
  Mathlib: [`Preord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Category/Preord.lean#L25 "Preord"), [`PartOrd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Category/PartOrd.lean#L28 "PartOrd").
  Reading: Riehl §1.1; Leinster Examples 1.1.3.

Exercises:

- Show that Cat has a terminal object and binary products.
- Show that the forgetful functor from G-sets to sets is faithful and represented by G acting on itself.

## Scope boundaries

Out of scope here, and covered elsewhere:

- [Categories of groups, rings, modules and other algebraic objects](../../../Algebra/categories-of-algebraic-structures/README.md)
- [Group-theoretic content of one-object groupoids (Cayley's theorem and actions)](../../../GroupTheory/README.md)
- Categories of topological spaces
- [Monoidal structures on these examples](../../monoidal-categories/README.md)

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot. Numbered references in this guide use that edition.
- Tom Leinster, *Basic Category Theory*, Cambridge Studies in Advanced Mathematics 143, Cambridge University Press, 2014 (arXiv:1612.09375).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
