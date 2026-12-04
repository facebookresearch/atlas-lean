# The native external graded action and module laws

Let $I$ be an additive monoid and $J$ a degree-label type with shifts $i+_v j$. Let $(A_i)$ and $(M_j)$ be families of additive monoids, and equip the tagged union of the $A_i$ with its graded monoid structure. The native graded-module record supplies homogeneous actions $A_i\times M_j\to M_{i+_v j}$, the unit and associativity laws on tagged elements, both distributivity laws, and the two zero-action laws. These are data and their laws. This record assumes additive monoids rather than additive commutative groups, and it does not separately require a global additive-action law on the degree labels.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule, lines 43–44 and its full implementation.
