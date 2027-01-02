# Steinhaus's theorem for difference sets

Let $G$ be a locally compact topological group written additively, not necessarily abelian, with its Borel σ-algebra.
Let $\mu$ be a left Haar measure on $G$: it is invariant under left translation, finite on compact sets and positive on nonempty open sets.
Assume $\mu$ is inner regular, meaning that the measure of every Borel set is the supremum of the measures of its compact subsets.

For any Borel set $E\subseteq G$ with $\mu(E)>0$, possibly infinite, the difference set

$$
E-E=\{x+(-y):x,y\in E\}
$$

contains an open neighbourhood of $0$.

## Sources

- Pinned Mathlib, [`MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L629-L640), the additive version of `div_mem_nhds_one_of_haar_pos`.
