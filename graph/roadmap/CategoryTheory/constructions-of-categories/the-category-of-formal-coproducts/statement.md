# The category of formal coproducts: definition

Given a category $C$, a formal coproduct is an indexed family $(X_i)_{i\in I}$ of its objects. A morphism to $(Y_j)_{j\in J}$ consists of a function $u:I\to J$ and arrows $X_i\to Y_{u(i)}$. Identities use the identity index function and identity arrows; composition composes the index maps and corresponding arrows.

Source: Mathlib, [`CategoryTheory.Limits.FormalCoproduct.category`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FormalCoproducts/Basic.lean#L66 "CategoryTheory.Limits.FormalCoproduct.category").
