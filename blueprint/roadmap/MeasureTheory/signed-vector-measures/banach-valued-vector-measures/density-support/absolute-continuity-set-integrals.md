# Bochner set integrals are uniformly small on sets of small measure

For a Bochner-integrable function \(f\) into a real or complex Banach space and any positive measure \(\mu\), for every \(\varepsilon\) > 0 there is delta > 0 such that \(\mu(A)\) < delta implies \(\int_{A}\) \(\lVert f\rVert\) \(d\)μ < \(\varepsilon\) for every measurable A. In particular the norm of \(\int_{A}\) \(f\) tends to zero as \(\mu(A)\) tends to zero.

## Proof outline

Apply the small-set \(L^1\) estimate for the one-function uniformly integrable family, then the integral norm inequality.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Norm of an integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [An integrable function has small L1 indicator norm on small sets](l1-indicator-small-set-norm.md)

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/UniformIntegrable.lean). MemLp.eLpNorm_indicator_le, lines 395-401, and uniformIntegrable_const, lines 715-720; both complete proofs read.
