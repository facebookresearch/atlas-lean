# Subfunctors of a set-valued functor

For a functor $F:C\to\mathrm{Set}$, a subfunctor specifies a subset $S_X$ of $F(X)$ for each object $X$. Every arrow $f:X\to Y$ must send $S_X$ into $S_Y$ under $F(f)$.

## Idea

Once the subsets are chosen, the action on arrows is forced: restrict the maps already supplied by the functor.

## Statements

- [Subfunctors of a set-valued functor: definition](statement.md) (`CategoryTheory.Subfunctor`)

## In Mathlib

- [Take the equalizer of two natural transformations by selecting elements where their components agree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subfunctor/Equalizer.lean#L33 "CategoryTheory.Subfunctor.equalizer")
- [Form a subfunctor from the componentwise ranges of a natural transformation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subfunctor/Image.lean#L34 "CategoryTheory.Subfunctor.range")
- [Identify subfunctors, ordered by inclusion, with categorical subobjects of a set-valued functor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subfunctor/Subobject.lean#L60 "CategoryTheory.Subfunctor.orderIsoSubobject")
