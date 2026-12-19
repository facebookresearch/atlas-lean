# Mapping a pullback square

Let a square in C be a pullback and let F:C → D preserve the limit of the cospan formed by its two legs into the lower-right object. Applying F to the square gives a pullback in D.

## Idea

For the pullback of two maps of sets, an element is a pair with matching images. Commutativity only gives a map to the set of matching pairs; the pullback condition says each such pair is reached exactly once.

## Statements

- [Pullback preservation for a particular square](pullback-preservation-for-a-particular-square.md) — `CategoryTheory.Square.IsPullback.map`.

## In Mathlib

- [The limiting cone on the image cospan — `CategoryTheory.Limits.isLimitPullbackConeMapOfIsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Pullbacks.lean#L79 "CategoryTheory.Limits.isLimitPullbackConeMapOfIsLimit")
