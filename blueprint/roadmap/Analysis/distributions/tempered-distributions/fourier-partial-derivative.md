# Fourier symbols of tempered partial derivatives

For u∈S_prime(R^n,C), F(D^alpha u)=(2pi i xi)^alpha F u, with the native2pi Fourier convention.

## Proof sketch

For one derivative evaluate both sides on a Schwartz test. The test Fourier derivative identity partial_j(F phi)=F(−2pi i xi_j phi), combined with the transpose minus sign, gives F(partial_j u)=2pi i xi_j F u. Iterate the commuting coordinate derivatives to obtain the multi-index formula. Multiplication by the polynomial symbol is a permitted temperate multiplier.

## Depends on

- [Partial derivatives of a tempered distribution](tempered-partial-derivative.md)
- [Fourier transform on the native tempered-distribution space](fourier-transform-tempered-distribution.md)

## Proof depends on

- [Smooth polynomial-growth multipliers act on Schwartz functions](temperate-multiplier-on-schwartz.md)
- [Fourier transform exchanges Schwartz differentiation and multiplication](../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/schwartz-fourier-derivative.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), TemperedDistribution.fourier_lineDerivOp_eq and lineDerivOp_fourier_eq, native transpose formulas.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.1 Fourier derivative convention and proof of Theorem6.2.3.
