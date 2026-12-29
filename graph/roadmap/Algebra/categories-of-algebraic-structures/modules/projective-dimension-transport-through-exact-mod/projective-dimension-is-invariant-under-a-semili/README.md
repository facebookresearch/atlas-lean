# Projective dimension is invariant under a semilinear equivalence

Let $e:R\to S$ be a ring isomorphism and let $M,N$ be left modules over $R,S$, respectively. Each ring must be small relative to its module’s universe: its underlying set is in bijection with a set in that universe. Suppose $h:M\to N$ is an additive bijection satisfying $h(rm)=e(r)h(m)$ for all $r,m$. Then $M$ and $N$ have equal projective dimension. This dimension measures the least length of a projective resolution; it can be infinite, and the zero module has the separate bottom value below zero.

## Idea

The scalar isomorphism lets one translate a lifting problem in either direction. In particular, projective terms and the exact sequences used to resolve a module correspond after changing scalars. A finite bound can therefore be carried back as well as forward.

Source: Mathlib, [`ModuleCat.projectiveDimension_eq_of_semiLinearEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ProjectiveDimension.lean#L85 "ModuleCat.projectiveDimension_eq_of_semiLinearEquiv").

## Statements

- [Projective dimension is invariant under a semilinear equivalence](statement.md)

## In Mathlib

- [`ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ProjectiveDimension.lean#L56 "ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv") — transport of a finite bound.
