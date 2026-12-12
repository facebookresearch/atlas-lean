# Constructions of categories: a curriculum guide

Most categories met after the first examples are built from others. This guide orders the constructions a first graduate course uses: products and joins, subcategories and quotients, free categories on quivers, arrow, slice and comma categories, categories of elements and the Grothendieck construction, and idempotent completion.

Each entry names the standard statement or definition, the canonical Atlas page when one exists, the pinned Mathlib declarations that state it, and where to read it. Mathlib links point to source lines at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Prerequisites

Categories, functors and natural transformations, and the Yoneda lemma for the category of elements, from the [categories and functors guide](../../categories-and-functors/curriculum/README.md); the standard examples from the [examples guide](../../examples-of-categories/curriculum/README.md).

## Reading order

1. [Products and sums](#products-and-sums)
2. [Subcategories and quotients](#subcategories-and-quotients)
3. [Comma constructions](#comma-constructions)
4. [Completions and diagrams](#completions-and-diagrams)

## Products and sums

- **Product of categories** (undergraduate). C × D has pairs of objects and pairs of arrows; Π_i C_i is defined componentwise.
  Mathlib: [`CategoryTheory.prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Products/Basic.lean#L44 "CategoryTheory.prod"), [`CategoryTheory.pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Pi/Basic.lean#L30 "CategoryTheory.pi").
  Reading: Riehl Def. 1.3.12; Leinster §1.1.
- **Coproduct and join of categories** (graduate). The disjoint union of categories, and the join C ⋆ D adding one arrow from each object of C to each object of D.
  Mathlib: [`CategoryTheory.Sigma.sigma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sigma/Basic.lean#L67 "CategoryTheory.Sigma.sigma"), [`CategoryTheory.Join`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Join/Basic.lean#L47 "CategoryTheory.Join").

Exercises:

- Show that functors C × D → E correspond to functors C → Fun(D, E).
- Describe the join of a category with the terminal category.

## Subcategories and quotients

- **Full, wide and induced subcategories** (undergraduate). A full subcategory keeps all arrows between chosen objects; a wide subcategory keeps all objects and a subclass of arrows closed under composition and identities.
  Mathlib: [`CategoryTheory.ObjectProperty.FullSubcategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/FullSubcategory.lean#L38 "CategoryTheory.ObjectProperty.FullSubcategory"), [`CategoryTheory.WideSubcategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Widesubcategory.lean#L101 "CategoryTheory.WideSubcategory"), [`CategoryTheory.InducedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/InducedCategory.lean#L45 "CategoryTheory.InducedCategory").
  Reading: Riehl §1.1; Leinster §1.2.
- **Quotient categories by a congruence** (graduate). A congruence on hom-sets compatible with composition gives a quotient category with a universal functor.
  Mathlib: [`CategoryTheory.Quotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Quotient.lean#L124 "CategoryTheory.Quotient"), [`CategoryTheory.Quotient.category`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Quotient.lean#L154 "CategoryTheory.Quotient.category").
- **Free category on a quiver (path category)** (graduate). Paths in a quiver form the free category on it: prefunctors out of the quiver correspond to functors out of the path category.
  Mathlib: [`CategoryTheory.Paths`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/PathCategory/Basic.lean#L32 "CategoryTheory.Paths").
  Reading: Riehl Lemma 1.6.11.

Exercises:

- Show that the inclusion of a full subcategory is fully faithful.
- Show that functors out of the free category on a quiver correspond to quiver morphisms.

## Comma constructions

- **Arrow category** (undergraduate). Objects are arrows of C, morphisms are commutative squares.
  Mathlib: [`CategoryTheory.Arrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Arrow.lean#L34 "CategoryTheory.Arrow").
  Reading: Riehl §1.6; Leinster §2.3.
- **Slice and coslice categories** (undergraduate). C/c has arrows into c as objects and commuting triangles as morphisms; c/C dually.
  Mathlib: [`CategoryTheory.Over`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L39 "CategoryTheory.Over"), [`CategoryTheory.Under`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L631 "CategoryTheory.Under").
  Reading: Riehl Exercise 1.3.vii; Leinster §2.3.
- **Comma categories and structured arrows** (graduate). For F: A → C and G: B → C, (F ↓ G) has triples (a,b,f: Fa → Gb); structured arrows are the case where one functor picks an object.
  Mathlib: [`CategoryTheory.Comma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Basic.lean#L67 "CategoryTheory.Comma"), [`CategoryTheory.StructuredArrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean#L44 "CategoryTheory.StructuredArrow"), [`CategoryTheory.CostructuredArrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean#L486 "CategoryTheory.CostructuredArrow").
  Reading: Riehl Exercise 1.4.vii; Leinster Def. 2.3.1.
- **Category of elements** (graduate). ∫F has pairs (c, x ∈ Fc); for a presheaf it is equivalent to the comma category (yoneda ↓ F); a representation of F is a terminal object of ∫F in Riehl's convention (Def. 2.4.2, Prop. 2.4.8). Mathlib builds the category of elements of a presheaf over Cᵒᵖ, so the same object appears there as initial, and the comma equivalence is stated for the opposite of the category of elements.
  Mathlib: [`CategoryTheory.Functor.Elements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Elements.lean#L48 "CategoryTheory.Functor.Elements"), [`CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Elements.lean#L208 "CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence"), [`CategoryTheory.Functor.Elements.isInitialOfRepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Elements.lean#L316 "CategoryTheory.Functor.Elements.isInitialOfRepresentableBy").
  Reading: Riehl Defs. 2.4.1, 2.4.2, Lemma 2.4.7, Prop. 2.4.8; Leinster §6.2.
- **Grothendieck construction** (graduate). A functor F: C → Cat gives a category ∫F of pairs (c, x ∈ F c), generalizing the category of elements.
  Mathlib: [`CategoryTheory.Grothendieck`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Grothendieck.lean#L72 "CategoryTheory.Grothendieck").

Exercises:

- Show that the slice category C/c is the comma category of the identity functor over c.
- For a presheaf F, show that a representation of F is the same as a terminal object of its category of elements (one of Riehl's Prop. 2.4.8 cases).
- Show that the category of elements of a representable presheaf C(−,c) is isomorphic to the slice C/c.

## Completions and diagrams

- **Idempotent completion (Karoubi envelope)** (graduate). Formally splitting all idempotents gives the idempotent completion, which is idempotent complete.
  Mathlib: [`CategoryTheory.Idempotents.Karoubi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean#L42 "CategoryTheory.Idempotents.Karoubi"), [`CategoryTheory.IsIdempotentComplete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Basic.lean#L53 "CategoryTheory.IsIdempotentComplete").
- **Graded objects and composable arrows** (graduate). Families of objects indexed by a type, and strings of n composable arrows as functors from Fin (n+1).
  Mathlib: [`CategoryTheory.GradedObject`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject.lean#L42 "CategoryTheory.GradedObject"), [`CategoryTheory.ComposableArrows`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ComposableArrows/Basic.lean#L65 "CategoryTheory.ComposableArrows").

Exercises:

- Show that the idempotent completion of the category of free modules of finite rank over a ring is the category of finitely generated projective modules.
- Describe a composable string of two arrows as a functor out of a three-object poset.

## Scope boundaries

Out of scope here, and covered elsewhere:

- Localization and the calculus of fractions
- Fibered categories, pseudofunctors and descent
- Enriched functor categories and Day convolution
- [Homological constructions on graded objects and composable arrows](../../homological-algebra/README.md)

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot. Numbered references in this guide use that edition.
- Tom Leinster, *Basic Category Theory*, Cambridge Studies in Advanced Mathematics 143, Cambridge University Press, 2014 (arXiv:1612.09375).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
