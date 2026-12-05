# Partial derivatives of a tempered distribution

For scalar tempered distributions on R^n, define partial_j u by(partial_j u)(phi)=−u(partial_j phi), and iterate to obtain D^alpha u. These are continuous complex-linear operations on the native pointwise topology. On regular locally integrable functions, their restriction to compactly supported tests is the usual weak derivative convention.

## Construction

Schwartz differentiation is continuous in its defining seminorm topology, so precomposition and the sign define a continuous tempered functional. Pointwise continuity follows by evaluation on one differentiated test. The displayed formula is exactly the defining integration-by-parts condition for weak derivatives.

## Depends on

- [Tempered distributions with the native pointwise topology](tempered-distribution.md)
- [The native Schwartz function space and its defining topology](../schwartz-space/schwartz-function-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), TemperedDistribution.instLineDeriv, lineDerivOp_apply_apply and the test-precomposition construction.
- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), §9.1 weak derivative convention, printed pp.263–264.
