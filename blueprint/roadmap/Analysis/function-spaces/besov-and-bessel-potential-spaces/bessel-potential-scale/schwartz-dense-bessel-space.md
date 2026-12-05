# Schwartz functions are dense in finite-p Bessel spaces

For s∈R and 1≤p<infinity, the regular Schwartz distributions are dense in H_p^s(R^n).

## Proof sketch

Given u, approximate its Lp coordinate J^s u by Schwartz functions, using the native dense Schwartz-to-Lp map. Apply J^(-s), which preserves Schwartz functions by the temperate-symbol construction, and use the defining H_p^s norm to obtain convergence. No density claim is made for p=infinity.

## Depends on

- [Bessel-potential spaces H_p^s](bessel-potential-space.md)
- [The native Schwartz function space and its defining topology](../../../distributions/schwartz-space/schwartz-function-space.md)

## Proof depends on

- [Bessel-potential spaces are Banach spaces](bessel-potential-space-complete.md)
- [Bessel symbols and potentials on tempered distributions](bessel-symbol-and-potential.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem6.2.3, Schwartz density and proof, printed pp.141–142.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Schwartz-function definition and its seminorm topology — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean), SchwartzMap.denseRange_toLpCLM, actual finite-p statement and proof in Basic.lean.
