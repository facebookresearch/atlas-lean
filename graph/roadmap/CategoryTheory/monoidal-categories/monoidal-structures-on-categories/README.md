# Monoidal structures on categories

A monoidal structure on $C$ consists of a bifunctor $\otimes$, a unit object $I$, and natural isomorphisms $(X\otimes Y)\otimes Z\cong X\otimes(Y\otimes Z)$, $I\otimes X\cong X$, and $X\otimes I\cong X$. Tensoring arrows in one variable gives the two whiskerings, whose composite is their tensor. The associator satisfies the pentagon, and the associator and unitors satisfy the triangle law.

## Idea

Tensor products need not be literally equal after rebracketing. The pentagon makes the canonical ways of rebracketing four factors agree, which is what allows longer tensor expressions to be used without a fixed sequence of reassociations.

## Statements

- [Monoidal structures on categories](statement.md) (`CategoryTheory.MonoidalCategory`)

## In Mathlib

- Consequences of coherence include equality of the two unitors at the unit: [`CategoryTheory.MonoidalCategory.unitors_equal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/CoherenceLemmas.lean#L58 "CategoryTheory.MonoidalCategory.unitors_equal").
- Construct a monoidal structure from a curried tensor bifunctor, a unit object, and natural associator and unitor isomorphisms satisfying the pentagon and triangle identities: [`CategoryTheory.MonoidalCategory.ofBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Multifunctor.lean#L134 "CategoryTheory.MonoidalCategory.ofBifunctor").
