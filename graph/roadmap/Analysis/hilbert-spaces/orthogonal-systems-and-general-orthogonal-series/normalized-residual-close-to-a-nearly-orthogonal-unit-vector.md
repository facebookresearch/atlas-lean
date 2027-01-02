# The normalized residual of a nearly orthogonal unit vector is close to it

Let $H$ be a real or complex Hilbert space, $K\subseteq H$ a closed subspace with orthogonal projection $P$, and $v\in H$ a unit vector with $\|Pv\|<1$. Then $r=v-Pv$ is nonzero, $e=r/\|r\|$ is a unit vector orthogonal to $K$, and

$$
\|v-e\|\le2\|Pv\|.
$$

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md): Hilbert spaces.
- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the orthogonal projection onto a closed subspace.

## Proof depends on

- The residual $v-Pv$ is orthogonal to $K$ (Mathlib, `Submodule.sub_starProjection_mem_orthogonal`) and is the projection of $v$ onto $K^\perp$ (Mathlib, `Submodule.starProjection_orthogonal_val`), so the Pythagorean identity for the two projections, $\|v\|^2=\|Pv\|^2+\|P_{K^\perp}v\|^2$ (Mathlib, `norm_sq_eq_add_norm_sq_projection`), reads $\|v\|^2=\|Pv\|^2+\|v-Pv\|^2$.
- A nonzero vector divided by its norm has norm $1$ (Mathlib, `norm_smul_inv_norm`).
- The norm is homogeneous and satisfies the triangle inequality (Mathlib, `norm_smul`, `norm_add_le`).
- For $0\le s\le1$, $1-s\le1-s^2$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
