# Uniform convexity of a Banach norm

A K-normed space E is uniformly convex if for every epsilon>0 there is delta>0 such that unit vectors x,y with ||x−y||≥epsilon satisfy ||x+y||≤2−delta. The closed-unit-ball variant is equivalent. No completeness is needed for this property.

## Construction

This is the pinned UniformConvexSpace class. Its sphere-to-ball lemma uses the underlying real normed space and applies to complex spaces by scalar restriction.

## Depends on

- [Normed vector space](../../normed-spaces/normed-space.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Uniform.lean), UniformConvexSpace and exists_forall_closed_ball_dist_add_le_two_sub.
