# The function ring at the generic point

Let $X$ be a scheme with nonempty irreducible underlying space, and let $η$ be its generic point, whose closure is all of $X$. Mathlib’s function ring of $X$ is the stalk of its structure sheaf at $η$: its elements are germs of local sections at that point. The declaration returns a commutative ring, not a field structure.

Source: Mathlib, [`AlgebraicGeometry.Scheme.functionField`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/FunctionField.lean#L37 "AlgebraicGeometry.Scheme.functionField").
