# Smooth polynomial-growth multipliers act on Schwartz functions

If m:R^n→C is smooth and each derivative has a polynomial-growth bound, multiplication phi↦m phi is a continuous complex-linear map S(R^n)→S(R^n). Its transpose acts continuously on the pointwise tempered-distribution space by (m u)(phi)=u(m phi).

## Proof sketch

Leibniz expresses each weighted derivative of m phi as a finite sum of derivatives of m times derivatives of phi. A polynomial-growth bound of orderN for those derivatives bounds the chosen output seminorm by a finite sum of input seminorms with weight enlarged byN, including weight0 near the origin. This proves continuity without a completeness theorem. Transposition is continuous in the pointwise topology because each evaluation uses one fixed multiplied test.

## Depends on

- [The native Schwartz function space and its defining topology](../schwartz-space/schwartz-function-space.md)
- [Tempered distributions with the native pointwise topology](tempered-distribution.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), TemperedDistribution.smulLeftCLM and its precomposition construction.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.2, polynomial-growth Bessel symbols on Schwartz functionals.
