# The module structure on a graded direct sum

Let $I$ be an additive monoid of scalar degrees and $J$ a type of module degrees, both with decidable equality. Fix an operation $I\times J\to J$, written $(i,j)\mapsto i+_{\!v}j$; no separate action laws on the indices are assumed. Let the additive commutative monoids $A_i$ form a graded semiring, and let the $M_j$ be additive commutative monoids. Suppose maps $A_i\times M_j\to M_{i+_{\!v}j}$ give scalar multiplication. On elements tagged with their degrees, the scalar unit acts as the identity and $(ab)x=a(bx)$ for every pair of scalars $a,b$ and module element $x$. For fixed degrees $i,j$, the map preserves addition and zero in each argument when the other is fixed. Then the direct sum of the $M_j$ is a semimodule over the direct sum of the $A_i$.

## Idea

To act on a finite sum, distribute over pairs of homogeneous terms. Every pair has a specified output degree, so contributions landing in that degree can be added.

## Statements

- [The module structure on a graded direct sum](statement.md) (`DirectSum.Gmodule.module`)
