# C^n manifolds with corners

Let 𝕜 be a nontrivially normed field, E a normed 𝕜-vector space, H a topological
space, I: ModelWithCorners 𝕜 E H a model with corners, and M a topological space
with a charted-space structure modeled on H. For n ∈ ℕ∞ω, **IsManifold I n M**
says that the atlas of M is compatible with the groupoid of C^n local changes
of coordinates associated with I.

More precisely, for any two atlas charts e,e′: M ⇀ H, their transition
T = e⁻¹ ≫ e′ belongs to contDiffGroupoid n I. This means that both T and T⁻¹,
when read in E through I, are C^n on their overlap domains. For T the condition
is

$$
\operatorname{ContDiffOn}_{\mathbb k}\!\bigl(n,
        I\circ T\circ I^{-1},\ (I^{-1})^{-1}(\operatorname{source}T)
                                      \cap\operatorname{range}I\bigr),
$$

and the analogous condition holds for T⁻¹. The inverse image in this formula
uses the globally defined inverse map of the model with corners, restricted by
the intersection with its range.

The regularity parameter includes natural orders, ∞ and ω: n = 0 gives the
topological compatibility condition, n = ∞ the smooth one, and n = ω the
analytic one. Boundary and corners are controlled by I. This predicate alone
does not impose finite dimension, Hausdorffness, second countability or
completeness; those are additional hypotheses when needed.

## Sources

- Mathlib v4.36.0, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  [IsManifold](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L777 "IsManifold"),
  together with contDiffPregroupoid and contDiffGroupoid in the same module.
