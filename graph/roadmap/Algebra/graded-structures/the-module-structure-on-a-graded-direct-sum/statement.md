# The module structure on a graded direct sum

Let $I$ be an additive monoid of scalar degrees and $J$ a type of module degrees, both with decidable equality. Fix an operation $I\times J\to J$, written $(i,j)\mapsto i+_{\!v}j$; no independent action laws are assumed for this operation. Suppose the additive commutative monoids $A_i$ form a graded semiring and the additive commutative monoids $M_j$ carry a graded module structure over it: the scalar maps $A_i\times M_j\to M_{i+_{\!v}j}$ satisfy the graded module laws. Then the direct sum of the $M_j$ is a semimodule over the direct sum of the $A_i$.

Source: Mathlib, [DirectSum.Gmodule.module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean#L138 "DirectSum.Gmodule.module").
