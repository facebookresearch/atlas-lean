# The local ring at the generic point

Let $X$ be a scheme with nonempty irreducible underlying space, and let $η$ be its generic point, whose closure is all of $X$. Mathlib’s function ring of $X$ is the stalk of its structure sheaf at $η$: its elements are germs of local sections at that point. The declaration returns a commutative ring, not a field structure.

## Idea

A germ at the generic point records a section only up to agreement on a smaller neighborhood. For an integral scheme this local ring is a field; irreducibility alone does not guarantee that.

## Statements

- [The function ring at the generic point](the-function-ring-at-the-generic-point.md) — `AlgebraicGeometry.Scheme.functionField`.
