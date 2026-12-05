# Dyadic blocks reconstruct a tempered distribution

For every u∈S_prime(R^n,C), sum_(j=0)^N Delta_j u converges to u in the native pointwise tempered-distribution topology.

## Proof sketch

The symbol sum telescopes to chi(2^(-N)xi). For every Schwartz test phi, chi(2^(-N)·)phi→phi in each Schwartz seminorm: the difference and all cutoff derivatives are supported at frequencies of size at least2^N, where one additional rapid-decay weight makes the seminorm tend to0. Apply the fixed continuous functional F u and Fourier inversion. This proves pointwise distribution convergence and does not claim weak and strong dual topologies coincide.

## Depends on

- [Inhomogeneous dyadic Fourier blocks](dyadic-fourier-blocks.md)

## Proof depends on

- [The native Schwartz function space and its defining topology](../../../distributions/schwartz-space/schwartz-function-space.md)
- [Fourier transform on the native tempered-distribution space](../../../distributions/tempered-distributions/fourier-transform-tempered-distribution.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Lemma6.1.7 partition identity and the reconstruction used in the proof of Theorem6.2.4, printed pp.136,143.
