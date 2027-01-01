# Almost-everywhere finiteness of a Radon–Nikodym derivative

Let $\mu$ and $\nu$ be measures on the same measurable space $X$. Suppose $\mu$ is $\sigma$-finite, meaning that countably many measurable sets of finite $\mu$-measure cover $X$. Then the Radon–Nikodym derivative of $\mu$ relative to $\nu$ is finite at $\nu$-almost every point.

Here the derivative takes values in $[0,+\infty]$ and is the density of the absolutely continuous part of $\mu$ in its Lebesgue decomposition relative to $\nu$. It is defined to be zero if no such decomposition exists. No $\sigma$-finiteness of $\nu$ or absolute continuity of $\mu$ is assumed. If $\nu=0$, the conclusion is vacuous.

## Sources

- Mathlib, [`MeasureTheory.Measure.rnDeriv_lt_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L384-L391).
