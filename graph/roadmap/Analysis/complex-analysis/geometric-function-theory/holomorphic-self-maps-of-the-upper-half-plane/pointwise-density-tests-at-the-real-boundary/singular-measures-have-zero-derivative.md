# Mutually singular measures have zero Radon–Nikodym derivative

Let $\rho$ and $\nu$ be measures on the same measurable space $X$. Suppose they are mutually singular: some measurable $E\subseteq X$ satisfies $\rho(E)=0$ and $\nu(X\setminus E)=0$. Then the Radon–Nikodym derivative of $\rho$ relative to $\nu$ is zero $\nu$-almost everywhere.

The derivative here is the extended nonnegative density of the absolutely continuous part in the Lebesgue decomposition, defined to be zero if no decomposition exists. There is no finiteness hypothesis. When $\nu=0$ the almost-everywhere assertion is vacuous.

## Sources

- Mathlib, [`MeasureTheory.Measure.MutuallySingular.rnDeriv_ae_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L296-L301).
