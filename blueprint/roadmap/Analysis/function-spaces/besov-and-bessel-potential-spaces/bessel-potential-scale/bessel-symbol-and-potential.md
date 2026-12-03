# Bessel symbols and potentials on tempered distributions

For s∈R let w_s(xi)=(1+4pi²||xi||²)^(s/2). Define J^s u=F_inverse(w_s F u) on S_prime(R^n,C), using the native2pi Fourier convention. Every J^s is a continuous complex-linear automorphism, J^s J^t=J^(s+t), and J^0 is the identity.

## Construction

Repeated differentiation gives D^alpha w_s=w_(s−2|alpha|)P_alpha for a polynomial of degree at most|alpha|, so every derivative has polynomial growth. This also holds for w_(-s). The multiplier lemma makes both actions continuous. The identities follow from w_s w_t=w_(s+t) and distributional Fourier inversion. The factor4pi² converts the source’s angular-frequency convention to the native2pi convention.

## Depends on

- [Fourier transform on the native tempered-distribution space](../../../distributions/tempered-distributions/fourier-transform-tempered-distribution.md)
- [Smooth polynomial-growth multipliers act on Schwartz functions](../../../distributions/tempered-distributions/temperate-multiplier-on-schwartz.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.2 definition of J^s preceding Lemma6.2.1, printed p.139.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), smulLeftCLM and FourierPair/FourierInvPair identities.
