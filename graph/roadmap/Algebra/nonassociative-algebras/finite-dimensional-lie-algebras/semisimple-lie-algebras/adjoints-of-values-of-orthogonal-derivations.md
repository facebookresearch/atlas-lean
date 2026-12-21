# The Killing orthogonal of the inner derivations

Let $L$ be a Lie algebra over a field $k$. Write $A=\operatorname{Der}_k(L)$ for the Lie algebra of $k$-linear derivations, with the commutator bracket. For $x\in L$, put $\operatorname{ad}x:y\mapsto[x,y]$. Let $I=\operatorname{ad}(L)$ and let $B$ be the Killing form of $A$. Set

$$
I^\perp=\{D\in A:B(\operatorname{ad}y,D)=0\text{ for every }y\in L\}.
$$

For every $D\in I^\perp$ and every $x\in L$, one has $\operatorname{ad}(D(x))\in I^\perp$.

For $S,T\in A$, the value $B(S,T)$ is the trace on $A$ of $U\mapsto[S,[T,U]]$. The trace is taken to be zero if $A$ has no finite basis. No hypothesis on characteristic, dimension or nondegeneracy is imposed.

## Sources

- Mathlib, [`LieDerivation.IsKilling.ad_mem_orthogonal_of_mem_orthogonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L65-L68 "LieDerivation.IsKilling.ad_mem_orthogonal_of_mem_orthogonal"). The Lie submodule used in its proof is [`LieDerivation.IsKilling.rangeAdOrthogonal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L50-L59 "LieDerivation.IsKilling.rangeAdOrthogonal").
- Mathlib, [`LieDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Basic.lean#L43-L46 "LieDerivation"), [`LieDerivation.lie_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Basic.lean#L323-L325 "LieDerivation.lie_apply") and [`LieDerivation.ad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L44-L52 "LieDerivation.ad") for the derivations, their bracket and the adjoint map.
- Mathlib, [`killingForm_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L377-L378 "killingForm_apply_apply"), [`LinearMap.trace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Trace.lean#L75-L76 "LinearMap.trace") and [`LinearMap.BilinForm.mem_orthogonal_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean#L107-L109 "LinearMap.BilinForm.mem_orthogonal_iff") for the trace convention and the order of the arguments.
