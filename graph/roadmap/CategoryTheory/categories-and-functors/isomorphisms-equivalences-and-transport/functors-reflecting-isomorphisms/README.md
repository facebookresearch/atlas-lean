# Functors reflecting isomorphisms

A functor $F:C\to D$ reflects isomorphisms if for every arrow $f$ of $C$, invertibility of $F(f)$ in $D$ implies invertibility of $f$ in $C$.

## Idea

Every functor sends an inverse to an inverse. Reflection is the converse test: it rules out a noninvertible arrow acquiring an inverse under the functor.

## Statements

- [Functors reflecting isomorphisms: definition](statement.md) (`CategoryTheory.Functor.ReflectsIsomorphisms`)

## In Mathlib

- [A functor reflecting isomorphisms and preserving monos and epis into a balanced category makes its source balanced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/ReflectsIso/Balanced.lean#L36 "CategoryTheory.Functor.balanced_of_preserves")
