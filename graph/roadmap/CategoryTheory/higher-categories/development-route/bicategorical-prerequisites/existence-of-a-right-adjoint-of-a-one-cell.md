# Existence of a right adjoint of a one-cell

Let $f:a\to b$ be a one-cell in a bicategory. The predicate
`IsLeftAdjoint` on $f$ says that the type of pairs consisting of a
one-cell $r:b\to a$ and an adjunction $f\dashv r$ is nonempty.

Write $f;r$ for $f$ followed by $r$. The adjunction in such a pair
has a unit $1_a\Rightarrow f;r$ and a counit $r;f\Rightarrow 1_b$
satisfying both triangle equations. The predicate does not specify a
choice of pair.

## Sources

- Mathlib, [`CategoryTheory.Bicategory.IsLeftAdjoint`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L298-L307).
