# Realizing finite continuous actions as fibers

Let $C$ be a Galois category and $F$ a fiber functor to finite sets in the universe of the objects of $C$. Write $G=\operatorname{Aut}(F)$ with its topology induced by evaluation on fibers. If $G$ acts continuously on a finite discrete set $S$, there exist an object $A$ of $C$ and a $G$-equivariant bijection $F(A)\cong S$. On $F(A)$ a natural automorphism acts by its component at $A$.

## Idea

A transitive finite action can be described by a coset space for an open stabilizer. Once those actions are realized, coproducts assemble their orbits into the given finite action.

## Statements

- [Lifting a finite continuous action to a Galois category (`CategoryTheory.PreGaloisCategory.exists_lift_of_continuous`)](statement.md)

## In Mathlib

- The action on each fiber and its equivariant maps: [`CategoryTheory.PreGaloisCategory.functorToAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Action.lean#L35 "CategoryTheory.PreGaloisCategory.functorToAction").
- Equivariant maps between fibers lift to morphisms: [`CategoryTheory.PreGaloisCategory.functorToAction_full`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Full.lean#L91 "CategoryTheory.PreGaloisCategory.functorToAction_full").
