# Profunctors

In Mathlib’s convention a profunctor from C to D with values in universe w is a functor from C to the functor category Dᵒᵖ → Type w: its values are types P(c,d), covariant in c and contravariant in d, and the two actions commute and respect composition and identities.

## Idea

A profunctor records a type for a pair of objects. One input acts forwards and the other backwards, as with postcomposition and precomposition in a hom set.

## Statements

- [Profunctors](statement.md) — `CategoryTheory.Profunctor`.
