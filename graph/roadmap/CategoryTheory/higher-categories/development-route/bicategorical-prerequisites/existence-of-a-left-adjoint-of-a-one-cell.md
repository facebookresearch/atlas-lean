# Existence of a left adjoint of a one-cell

Let $f:a\to b$ be a one-cell in a bicategory. The predicate
`IsRightAdjoint` on $f$ says that the type of pairs consisting of a
one-cell $\ell:b\to a$ and an adjunction $\ell\dashv f$ is nonempty.

Write $\ell;f$ for $\ell$ followed by $f$. The adjunction in such a pair
has a unit $1_b\Rightarrow \ell;f$ and a counit $f;\ell\Rightarrow 1_a$
satisfying both triangle equations. The predicate does not specify a
choice of pair.

## Sources

- Mathlib, [`CategoryTheory.Bicategory.IsRightAdjoint`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L324-L333).
