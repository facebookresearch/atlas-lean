# Bochner set integrals are uniformly small on sets of small measure

Let \(f\) be Bochner integrable into a real or complex Banach space with respect to a measure \(\mu\). For every \(\varepsilon>0\) there is \(\delta>0\) such that \(\int_A\lVert f\rVert\,d\mu<\varepsilon\) for every measurable \(A\) with \(\mu(A)<\delta\). In particular, the norm of \(\int_A f\,d\mu\) tends to zero as \(\mu(A)\) tends to zero.

## Proof outline

Apply the small-set \(L^1\) estimate for the one-function uniformly integrable family, then the integral norm inequality.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Norm of an integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [An Lp function has small indicator seminorm on small sets](l1-indicator-small-set-norm.md)

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; [source module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/UniformIntegrable.lean). MemLp.eLpNorm_indicator_le, lines 395-401, and uniformIntegrable_const, lines 715-720.
