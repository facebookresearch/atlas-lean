# Elements of a nonzero root space act nilpotently

Let $L$ be a finite-dimensional Lie algebra over a field $K$ of characteristic zero. Let $H$ be a nilpotent Lie subalgebra such that each operator $v\mapsto[h,v]$ for $h\in H$ is triangularizable over $K$. Write $I$ for the identity operator on $L$. Take a function $\chi:H\to K$ that is not identically zero. If $x\in L$ belongs to its generalised root space (for each $h$, some power of $\operatorname{ad}(h)-\chi(h)I$ kills $x$), then $\operatorname{ad}(x):v\mapsto[x,v]$ is nilpotent: some power is the zero operator on all of $L$.

Source: Mathlib, [`LieAlgebra.isNilpotent_ad_of_mem_rootSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Chain.lean#L414 "LieAlgebra.isNilpotent_ad_of_mem_rootSpace").
