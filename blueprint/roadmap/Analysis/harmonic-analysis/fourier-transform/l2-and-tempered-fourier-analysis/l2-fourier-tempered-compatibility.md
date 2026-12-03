# L2 Fourier transforms agree with distributional Fourier transforms

For every f∈L2(R^n,C), F_(S_prime)(i_2 f)=i_2(F_2 f) and F_inverse_(S_prime)(i_2 f)=i_2(F_2_inverse f). The ambient tempered-distribution topology is the native pointwise topology.

## Proof sketch

Both sides are continuous maps from L2 into pointwise S_prime: use the regular L2 embedding, the L2 isometry equivalence and continuous Schwartz-test precomposition. They agree on the dense Schwartz subspace by the regular-Schwartz Fourier identity and the native extension constructor. Equality is closed in the Hausdorff pointwise target, so density proves the first identity. Fourier inversion gives the second. This is exactly the pinned Lp.fourier_toTemperedDistribution_eq and inverse proof.

## Depends on

- [The unitary L2 Fourier transform on Euclidean space](l2-fourier-transform.md)
- [Lp functions embed as regular tempered distributions](../../../distributions/tempered-distributions/lp-regular-tempered-distribution.md)
- [Fourier transform on the native tempered-distribution space](../../../distributions/tempered-distributions/fourier-transform-tempered-distribution.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Fourier transform on L2 as a linear isometry equivalence — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean), MeasureTheory.Lp.fourier_toTemperedDistribution_eq and fourierInv_toTemperedDistribution_eq, full displayed proofs.
