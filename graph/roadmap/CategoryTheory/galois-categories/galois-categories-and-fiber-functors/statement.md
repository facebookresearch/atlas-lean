# The axioms of a Galois category

A category $C$ is Galois if it satisfies the following conditions. It has a terminal object, pullbacks, finite coproducts and quotients by actions of finite groups. For each monomorphism $i:X\to Y$ there is a morphism $j:Z\to Y$ such that $i$ and $j$ exhibit $Y$ as the coproduct of $X$ and $Z$. Finally, there exists a functor $F$ from $C$ to finite sets (in the universe of the morphisms of $C$) that preserves terminal objects, pullbacks, finite coproducts, epimorphisms and quotients by finite groups, and reflects isomorphisms. Such a functor is called a fiber functor.

## Sources

- The mathlib Community, *mathlib4*, [`CategoryTheory.GaloisCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L409 "CategoryTheory.GaloisCategory").
