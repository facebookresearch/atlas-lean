# The adjoint of a partial linear map

Let $\mathbb k$ be an RCLike field and let $E,F$ be normed inner-product spaces over $\mathbb k$, with $E$ complete. Let $T:D(T)\to F$ be a linear map on a submodule $D(T)\subseteq E$. Its partial adjoint has domain

$$D(T^\dagger)=\{y\in F:x\mapsto\langle y,Tx\rangle\text{ is continuous on }D(T)\}.$$

If $D(T)$ is dense, $T^\dagger y$ is the unique $z\in E$ with $\langle z,x\rangle=\langle y,Tx\rangle$ for every $x\in D(T)$. If the domain is not dense, this same continuity domain is used and the value on it is zero. The target space $F$ is not required to be complete.

For a partial operator $A$ on the complete space $E$, self-adjointness means $A^\dagger=A$, equality of both domains and values.

## Implementation

`LinearPMap.adjoint` in `Mathlib.Analysis.InnerProductSpace.LinearPMap`; the self-adjointness equality is `LinearPMap.isSelfAdjoint_def`. The dense-domain value characterization is `LinearPMap.adjoint_apply_eq`, and the non-dense-domain zero value is `LinearPMap.adjoint_apply_of_not_dense`.

## Sources

- Pinned Mathlib: [partial adjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L150 "LinearPMap.adjoint"), with its domain and non-dense-domain value; [self-adjointness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L233 "LinearPMap.isSelfAdjoint_def").
