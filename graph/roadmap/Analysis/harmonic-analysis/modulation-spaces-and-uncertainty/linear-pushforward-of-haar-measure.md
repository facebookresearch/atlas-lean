# Pushforward of Haar measure by an invertible linear map

Let $V$ be a finite-dimensional real normed vector space with its Borel σ-algebra.
Let $\mu$ be an additive Haar measure on $V$: it is translation invariant, finite on compact sets and positive on nonempty open sets.
If $L:V\to V$ is real linear and $\det L\ne 0$, its pushforward of $\mu$ is

$$
L_*\mu=|\det L|^{-1}\mu.
$$

Here $(L_*\mu)(A)=\mu(L^{-1}(A))$ for every Borel set $A\subseteq V$.
The formula includes dimension zero, where the determinant is $1$.

## Sources

- Pinned Mathlib, [`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L228-L257).
