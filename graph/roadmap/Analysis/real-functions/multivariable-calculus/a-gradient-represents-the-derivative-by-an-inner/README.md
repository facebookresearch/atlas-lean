# A gradient represents the derivative by an inner product

Let $H$ be a Hilbert space over $K$, the real or complex scalars (or a field with the same scalar and norm structure), $f:H→K$, and $x,v∈H$. To say that $v$ is a gradient of $f$ at $x$ means that $f$ has Fréchet derivative $h↦⟪v,h⟫$ at $x$: $h∈H$ is an increment at $x$, and the inner product is linear in its second argument (conjugate-linear in the first over complex scalars). Thus the error in this linear approximation, divided by $‖h‖$ for nonzero $h$, tends to zero as $h→0$.

## Idea

The functional $h↦⟪v,h⟫$ itself has gradient $v$ at every point. The vector is a way to represent a scalar-valued linear derivative using the geometry of the domain.

## Statements

- [A gradient at a point in a Hilbert space](a-gradient-at-a-point-in-a-hilbert-space.md) (`HasGradientAt`)
