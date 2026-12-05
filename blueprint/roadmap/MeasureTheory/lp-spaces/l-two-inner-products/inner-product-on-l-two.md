# Inner product on Bochner L2

For a measure μ, RCLike scalars k (including R and C), and a normed inner-product space E over k, L²(μ;E) has inner product ⟨u,v⟩=integral ⟨u(t),v(t)⟩dμ, with the original L² norm. Completeness of E is not needed for this inner-product structure.

## Sources

- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, existing public mathematical source — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean), L2.inner_def, integral_inner_eq_sq_eLpNorm and innerProductSpace, lines132–196.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, existing public mathematical source — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean), Lp.instCompleteSpace, lines387–388, specialized to p=2.

## Related statements

- [$L^p$ is complete for $1 \le p \le \infty$](../completeness-of-lp-spaces/inst-complete-space.md)
