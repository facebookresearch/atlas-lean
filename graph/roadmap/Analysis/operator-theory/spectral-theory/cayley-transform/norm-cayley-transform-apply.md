# Cayley transform preserves norms of vectors

Let $H$ be a complex Hilbert space, $A$ a bounded self-adjoint operator on $H$ and $U$ its [Cayley transform](cayley-transform.md). Then $\|Ux\| = \|x\|$ for every $x \in H$: $U$ is an isometry.

## Remarks

In general, if $H$ is a complete real or complex inner product space and $u \colon H \to H$ is a unitary continuous linear operator, then $\|u(x)\| = \|x\|$ for every $x \in H$.

## Sources

- Mathlib, [`ContinuousLinearMap.norm_map_of_mem_unitary`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L882 "ContinuousLinearMap.norm_map_of_mem_unitary"), for the remark.
