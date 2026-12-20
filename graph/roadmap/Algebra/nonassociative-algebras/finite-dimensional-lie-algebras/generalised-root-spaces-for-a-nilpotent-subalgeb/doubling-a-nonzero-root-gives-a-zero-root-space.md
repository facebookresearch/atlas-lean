# Doubling a nonzero root gives a zero root space

Let $L$ be a finite-dimensional Lie algebra over a field $K$ of characteristic zero with nondegenerate Killing form $(x,y)\mapsto\operatorname{tr}(\operatorname{ad}(x)\operatorname{ad}(y))$, where $\operatorname{ad}(x)v=[x,v]$. Fix a nilpotent self-normalizing subalgebra $H$ and suppose each $\operatorname{ad}(h)$, $h\in H$, is triangularizable over $K$. Write $I$ for the identity operator on $L$. For a function $\alpha:H\to K$ write $L_\alpha$ for the vectors $v$ such that for every $h$ some power of $\operatorname{ad}(h)-\alpha(h)I$ kills $v$. If $L_\alpha\ne0$ and $\alpha$ is not the zero function, then $L_{2\alpha}=0$.

Source: Mathlib, [`LieAlgebra.IsKilling.rootSpace_two_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/RootSystem.lean#L323 "LieAlgebra.IsKilling.rootSpace_two_smul").
