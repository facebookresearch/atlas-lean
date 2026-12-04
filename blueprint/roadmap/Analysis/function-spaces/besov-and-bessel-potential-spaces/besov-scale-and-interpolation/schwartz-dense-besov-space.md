# Schwartz functions are dense in finite-p finite-q Besov spaces

For s∈R and 1≤p,q<infinity, regular Schwartz distributions are dense in B_pq^s(R^n).

## Proof sketch

Truncate the block reconstruction. Finite frequency overlap bounds the Besov norm of the remainder by the tail of its weighted ellq sequence, which tends to0 because q is finite. Approximate each of the finitely many Lp blocks by Schwartz functions and apply an auxiliary smooth frequency cutoff equal1 on that block; this preserves Schwartz class and controls the Besov error by the uniform multiplier bounds. p is finite precisely for the Lp approximation step.

## Depends on

- [Inhomogeneous Besov spaces B_pq^s](besov-space.md)
- [The native Schwartz function space and its defining topology](../../../distributions/schwartz-space/schwartz-function-space.md)

## Proof depends on

- [Dyadic blocks reconstruct a tempered distribution](../dyadic-decomposition/dyadic-distribution-reconstruction.md)
- [Uniform Lp bounds for dyadic Bessel multipliers](../dyadic-decomposition/uniform-dyadic-multiplier-bounds.md)
- [Schwartz functions are dense in finite-p Bessel spaces](../bessel-potential-scale/schwartz-dense-bessel-space.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem6.2.4, density clause and its block proof, printed pp.142–143.
