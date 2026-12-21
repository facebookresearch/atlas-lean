# Unique gluing over covering sieves

A presheaf P of types in any fixed universe on a site (C,J) is a sheaf if, on every J-covering sieve of every X, a family of sections compatible under restrictions has a unique amalgamation in P(X). Here amalgamation means restriction along each arrow gives the prescribed section.

## Idea

On the ordinary open sets of a space, functions that agree on overlaps assign a single value at each point. Uniqueness is essential: it rules out two global sections with identical restrictions.

## Statements

- [Unique gluing over covering sieves](statement.md) — `CategoryTheory.Presieve.IsSheaf`.

## In Mathlib

- [The corresponding condition for presheaves with categorical coefficients — `CategoryTheory.Presheaf.IsSheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheaf.lean#L75 "CategoryTheory.Presheaf.IsSheaf")
