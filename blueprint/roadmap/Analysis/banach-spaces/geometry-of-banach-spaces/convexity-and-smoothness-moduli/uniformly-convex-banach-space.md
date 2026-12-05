# Uniform convexity of a Banach norm

A seminormed additive commutative group is uniformly convex if, for every $\varepsilon>0$, there is $\delta>0$ such that unit vectors $x,y$ with $\|x-y\|\ge\varepsilon$ satisfy $\|x+y\|\le2-\delta$. No completeness is needed. For a real normed vector space the same criterion may be imposed on the closed unit ball; a complex normed space uses its underlying real vector space for this implication.

## Sources

- The mathlib Community, [Uniform.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Uniform.lean#L36-L57), `UniformConvexSpace` and `exists_forall_closed_ball_dist_add_le_two_sub`.
