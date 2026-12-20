# Monoidal categories: a graduate reading guide

This guide sets out a reading order for a graduate elective on monoidal categories. It links the
field's existing pages and the Mathlib declarations that state each notion. It is an exposition:
it states no result of its own and counts toward no total.

## Before you start

- [Categories, functors and natural transformations](../../categories-and-functors/README.md):
  natural isomorphisms, equivalences and the Yoneda lemma.
- [Adjunctions and Kan extensions](../../adjunctions-and-kan-extensions/README.md) and
  [limits and colimits](../../limits-and-colimits/README.md): needed for closed structures
  and for colimit-preservation arguments.
- Tensor products of modules over a commutative ring, which supply the motivating example.

## Hypotheses and conventions

- *Monoidal* means weak. The associator and the two unitors are natural isomorphisms that satisfy
  the pentagon and triangle axioms. *Strict* means that all three are identities. Mac Lane's
  strictness theorem says that every monoidal category is monoidally equivalent to a strict one.
  The coherence theorem says that in the free monoidal category on a set, every diagram built from
  structure isomorphisms commutes (EGNO §§2.8–2.9).
- Coherence for braided and symmetric categories is a separate statement from monoidal coherence.
  It is mentioned here for orientation only and is not developed in the sources below.
- Everything here is 1-categorical. A category has objects in one universe and morphisms in
  another (`Category.{v} C`). Free constructions and functor categories need the usual smallness
  hypotheses. Monoidal ∞-categories and E_n-algebras are outside this guide; see the
  [higher categories guide](../../higher-categories/curriculum/README.md).

## Reading order

1. **Definition and first examples.** [CategoryTheory.MonoidalCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Category.lean#L161 "CategoryTheory.MonoidalCategory") packages the tensor
   functor, the unit and the coherence isomorphisms. The examples to work through are cartesian
   monoidal structures ([CategoryTheory.CartesianMonoidalCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L97 "CategoryTheory.CartesianMonoidalCategory")), modules over a commutative
   ring, and endofunctors under composition. A monoidal category is the same as a bicategory with
   one object ([CategoryTheory.MonoidalSingleObj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/SingleObj.lean#L44 "CategoryTheory.MonoidalSingleObj")), which leads into the higher categories
   guide.
2. **Coherence.** [CategoryTheory.FreeMonoidalCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Free/Basic.lean#L50 "CategoryTheory.FreeMonoidalCategory") is the free monoidal category on a
   type. [CategoryTheory.FreeMonoidalCategory.fullNormalizeIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Free/Coherence.lean#L296 "CategoryTheory.FreeMonoidalCategory.fullNormalizeIso") is the normalization isomorphism
   behind the coherence theorem. Read EGNO §§2.8–2.9 alongside it, and Kelly §1.1 for the
   enriched-category point of view.
3. **Monoidal functors and monoids.** Lax and strong monoidal functors are
   [CategoryTheory.Functor.LaxMonoidal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Functor.lean#L65 "CategoryTheory.Functor.LaxMonoidal") and [CategoryTheory.Functor.Monoidal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Functor.lean#L387 "CategoryTheory.Functor.Monoidal"). Monoid objects
   are [CategoryTheory.Mon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Mon.lean#L251 "CategoryTheory.Mon"). Monoid objects in `(Set, ×, 1)` are ordinary monoids, and a lax
   monoidal functor sends monoid objects to monoid objects. Read EGNO §2.4 for monoidal functors
   and their morphisms.
4. **Braided and symmetric categories.** See [CategoryTheory.BraidedCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L48 "CategoryTheory.BraidedCategory") and
   [CategoryTheory.SymmetricCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L363 "CategoryTheory.SymmetricCategory"). A worked result on the field page is
   [tensor inverses are unique up to isomorphism](../braided-and-symmetric-monoidal-categories/nonempty-iso-of-tensor-iso-tensor-unit.md).
   The Drinfeld center [CategoryTheory.Center](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Center.lean#L72 "CategoryTheory.Center") turns any monoidal category into a braided one.
5. **Closed monoidal categories.** [CategoryTheory.MonoidalClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L46 "CategoryTheory.MonoidalClosed") gives each functor
   `X ⊗ -` a right adjoint. A closed monoidal category whose tensor is cartesian is the cartesian
   closed structure in the definition of an elementary topos (see the
   [topos theory guide](../../topos-theory/curriculum/README.md)). Kelly §1.5 treats the
   biclosed case.
6. **Duals and rigidity.** See [CategoryTheory.ExactPairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Rigid/Basic.lean#L77 "CategoryTheory.ExactPairing") for exact pairings and
   [CategoryTheory.RigidCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Rigid/Basic.lean#L732 "CategoryTheory.RigidCategory") for rigid categories, following EGNO §2.10. Finite-dimensional
   vector spaces are rigid, and the evaluation and coevaluation maps satisfy the zigzag identities.
7. **Traces and the Int construction.** These are the field's existing developments, in this
   order:
   [symmetric traces and dual comparisons](../traced-categories-and-the-int-construction/symmetric-traces-and-dual-comparisons/README.md),
   [the Int construction](../traced-categories-and-the-int-construction/the-int-construction/README.md),
   [tensor structure and functoriality of Int](../traced-categories-and-the-int-construction/tensor-structure-and-functoriality-of-int/README.md),
   [extending traced functors along Int](../traced-categories-and-the-int-construction/extending-traced-functors-along-int/README.md), then the
   concrete models:
   [the relational model of symmetric trace](../traced-categories-and-the-int-construction/the-relational-model-of-symmetric-trace/README.md),
   [relations with disjoint-union tensor](../traced-categories-and-the-int-construction/relations-with-disjoint-union-tensor/README.md),
   [preorders and monotone relations](../traced-categories-and-the-int-construction/preorders-and-monotone-relations/README.md),
   [verification functors and feedback invariants](../traced-categories-and-the-int-construction/verification-functors-and-feedback-invariants/README.md)
   and [categories of partitions](../categories-of-partitions/README.md).
8. **Linear monoidal categories.** [CategoryTheory.MonoidalLinear](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Linear.lean#L33 "CategoryTheory.MonoidalLinear") makes the tensor product
   bilinear over a ring. This is where tensor and fusion categories start (EGNO Chapter 4), and
   where this guide stops.

## Examples and exercises

- Show that the left and right unitors agree at the unit object (EGNO §2.2).
- In `(Set, ×, 1)`, show that an object is dualizable exactly when it has one element. In
  finite-dimensional vector spaces under `⊗`, show that every object is dualizable.
- Equip ℤ-graded vector spaces with the Koszul sign braiding. Check the hexagon axioms and show
  that the braiding is symmetric.
- Show that in a closed monoidal category, each `X ⊗ -` preserves all colimits that exist.
- Show that the Drinfeld center of `(Set, ×)` is equivalent to `Set` with its symmetric braiding.

## Scope

- **Day convolution.** Taught in the
  [enriched categories guide](../../enriched-categories/curriculum/README.md), step 10.
- **Monoidal model categories and derived tensor products.** These live in
  [homotopical algebra](../../../Topology/homotopical-algebra/README.md).
- **Fusion and modular categories, and the representation theory behind them.** These are
  pointers only (EGNO Chapters 4–8).

## Sources

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, §§2.1–2.10 (authors' PDF).
- G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Reprints in Theory and Applications
  of Categories 10 (2005), §§1.1, 1.4, 1.5.
- N. Johnson, D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021
  (arXiv:2002.06055), §1.2.
