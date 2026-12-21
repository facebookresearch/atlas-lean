# Left derivation along a localization

Let $L:C\to D$ localize a class $W$ of arrows, and let $F:C\to H$. A pair consisting of $G:D\to H$ and $\alpha:GL\to F$ is left derived if it is a right Kan extension: for each functor $K:D\to H$, every natural transformation $KL\to F$ factors uniquely through $\alpha$ by a natural transformation $K\to G$.

## Idea

The direction of the comparison accounts for the apparently reversed terminology: maps point into the candidate left derived functor.

## Statements

- [Left derivation along a localization](statement.md) (`CategoryTheory.Functor.IsLeftDerivedFunctor`)

## In Mathlib

- Pointwise left derivability at a specified $X$: existence of the pointwise right Kan extension along the localization $Q$ at $Q(X)$: [`CategoryTheory.Functor.HasPointwiseLeftDerivedFunctorAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/PointwiseLeftDerived.lean#L44 "CategoryTheory.Functor.HasPointwiseLeftDerivedFunctorAt").
