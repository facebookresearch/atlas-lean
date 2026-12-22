# A gradient at a point in a Hilbert space

Let $H$ be a Hilbert space over $K$, the real or complex scalars (or a field with the same scalar and norm structure), $f:H→K$, and $x,v∈H$. To say that $v$ is a gradient of $f$ at $x$ means that $f$ has Fréchet derivative $h↦⟪v,h⟫$ at $x$: $h∈H$ is an increment at $x$, and the inner product is linear in its second argument (conjugate-linear in the first over complex scalars). Thus the error in this linear approximation, divided by $‖h‖$ for nonzero $h$, tends to zero as $h→0$.

Source: Mathlib, [`HasGradientAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Gradient/Basic.lean#L68 "HasGradientAt").
