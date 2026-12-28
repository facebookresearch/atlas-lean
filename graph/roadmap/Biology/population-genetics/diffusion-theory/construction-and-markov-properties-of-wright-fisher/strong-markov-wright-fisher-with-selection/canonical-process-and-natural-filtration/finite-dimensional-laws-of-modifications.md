# Finite-dimensional laws of modifications

Let $P$ be a measure on a measurable space $\Omega$. For each index $t$ in a set $T$, let $E_t$ be a measurable space and let $X_t,Y_t:\Omega\to E_t$ be functions. Suppose that for every $t\in T$, $X_t=Y_t$ almost everywhere for $P$. The exceptional set may depend on $t$.

For every finite $J\subseteq T$, including the empty set, the two maps to $\prod_{t\in J}E_t$ with coordinates $(X_t)_{t\in J}$ and $(Y_t)_{t\in J}$ have equal pushforwards of $P$.

Here the pushforward uses the product measurable structure and the following convention. For an almost everywhere measurable map, use a measurable representative. Otherwise the image of the zero measure is zero, and the image of a nonzero measure is the point mass at a fixed, arbitrarily chosen point of the target.

## Sources

- Mathlib, [`ProbabilityTheory.map_restrict_eq_of_forall_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/FiniteDimensionalLaws.lean#L87-L95), with the [pushforward convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L89-L102).
