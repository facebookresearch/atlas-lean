# Fourier transform exchanges Schwartz differentiation and multiplication

For a Schwartz function phi on R^n and a coordinate j, F(partial_j phi)=2pi i xi_j F phi and partial_(xi_j)(F phi)=F(−2pi i x_j phi). Iteration gives the corresponding multi-index identities, with the same native2pi Fourier normalization.

## Proof sketch

Integration by parts gives the first identity and differentiation under the absolutely convergent Schwartz integral gives the second. Rapid decay removes the boundary terms and supplies the integrable derivative majorants. The exact pinned formal Schwartz line-derivative identities implement both calculations; iteration of commuting coordinates gives the multi-index version.

## Depends on

- [The native Schwartz function space and its defining topology](../../../distributions/schwartz-space/schwartz-function-space.md)
- [Fourier transform on the Schwartz space](../fourier-transform-clm.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Fourier calculus on Schwartz functions — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean), SchwartzMap.fourier_lineDerivOp_eq and SchwartzMap.lineDerivOp_fourier_eq, lines185–202.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.1 Schwartz Fourier derivative identities.
