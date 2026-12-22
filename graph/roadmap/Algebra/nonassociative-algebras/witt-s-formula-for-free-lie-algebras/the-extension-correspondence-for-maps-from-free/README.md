# The extension correspondence for maps from free Lie generators

Let $R$ be a commutative ring, $X$ a set, and $L$ an $R$-Lie algebra. There is a bijection between functions $X\to L$ and $R$-linear bracket-preserving maps from the free Lie algebra on $X$ over $R$ to $L$. It sends a function to the homomorphism extending its values on the generators. The inverse evaluates a homomorphism at those generators. The set $X$ need not be finite or nonempty.

## Idea

A choice of images for two generators already determines the image of their bracket: take the bracket of the chosen images. Repeating this evaluation on bracketed expressions and extending linearly explains why extra values cannot be prescribed independently.

Source: Mathlib, [`FreeLieAlgebra.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Free.lean#L222 "FreeLieAlgebra.lift").

## Statements

- [The extension correspondence for maps from free Lie generators](statement.md)
