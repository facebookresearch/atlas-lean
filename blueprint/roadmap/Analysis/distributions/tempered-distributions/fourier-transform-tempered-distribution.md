# Fourier transform on the native tempered-distribution space

Use the Fourier kernel exp(−2pi i x·xi). For u∈S_prime(R^n,F), define (F u)(phi)=u(F phi) and (F_inverse u)(phi)=u(F_inverse phi). They are inverse continuous complex-linear maps in the pointwise topology, When F is a complete complex normed space, their action on regular Schwartz distributions agrees with the corresponding Fourier transforms of functions.

## Construction

Precompose a continuous Schwartz functional with the native continuous Schwartz Fourier map. Pointwise continuity follows from evaluation on a fixed transformed test. The inverse identities follow from Fourier inversion on Schwartz functions. The bilinear Schwartz Fourier-pairing identity proves agreement with the regular embedding; no Hermitian pairing convention is substituted.

## Depends on

- [Tempered distributions with the native pointwise topology](tempered-distribution.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, TemperedDistribution and its pointwise topology, regular Lp embeddings and Fourier operator — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean), TemperedDistribution.fourier_apply, fourierInv_apply, instFourierPair, instFourierPairInv and fourier_toTemperedDistributionCLM_eq.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.1 Fourier transform of Schwartz functionals.
