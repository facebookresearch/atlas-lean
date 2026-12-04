# Zero witnesses in directed module limits

For a semiring R and a directed preorder I with chosen decidable equality, let M_i be R-modules whose additive structures are commutative monoids, with compatible R-linear transition maps f_ij. If the canonical image of x∈M_i is zero in their direct limit, then there are j≥i and a comparison i≤j for which f_ij(x)=0. No global nonemptiness or injectivity of the transition maps is assumed.

## Proof sketch

Use the canonical linear equivalence from the direct-sum quotient to the disjoint-union quotient. Equality there has a witness in a common later component. Apply this equality criterion to x and zero; linearity sends zero to zero.

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/Module.lean), 258–271; directed-system laws and IsDirectedOrder retained.
