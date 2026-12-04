# The total module assembled from a graded module

Let $I$ be an additive monoid and $J$ a degree-label type with specified shifts, with decidable equality on both index types. Suppose every $A_i$ and $M_j$ is an additive commutative monoid, $(A_i)$ is a graded semiring, and $(M_j)$ has the full native graded-module action. Then the total direct sum $\bigoplus_jM_j$ carries an ordinary module structure over the semiring $\bigoplus_iA_i$. Its scalar action sums the homogeneous products into degree $i+_v j$. The graded unit, associativity, distributivity and zero laws give all ordinary module laws. Neither commutativity of the scalar semiring nor finiteness of the index families is required; the index and component types have independent universes.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule.module, lines 137–138 and its full implementation.
