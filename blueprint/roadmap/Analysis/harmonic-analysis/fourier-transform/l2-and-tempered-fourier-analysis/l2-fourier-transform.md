# The unitary L2 Fourier transform on Euclidean space

For n≥1, let F_2:L2(R^n,C)→L2(R^n,C) be the unique complex-linear isometry equivalence agreeing on Schwartz functions with integral exp(−2pi i x·xi)f(x) dx. Its inverse uses the positive exponential kernel. The measure is Lebesgue measure normalized by an orthonormal unit cube.

## Construction

The pinned native constructor extends the Schwartz Fourier equivalence along the dense Schwartz-to-L2 maps using its norm identity. Inversion on the dense subspace yields the inverse equivalence. This is the cycles-per-unit Fourier normalization; it is distinct from the existing unnormalized one-dimensional angular-frequency presentation.

## Depends on

- [The native Schwartz function space and its defining topology](../../../distributions/schwartz-space/schwartz-function-space.md)
- [Fourier transform on the Schwartz space](../fourier-transform-clm.md)

## Proof depends on

- [Fourier inversion formula](../fourier-inv-fourier-eq.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Fourier transform on L2 as a linear isometry equivalence — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean), MeasureTheory.Lp.fourierTransform_l_i (Lean identifier fourierTransformₗᵢ), its dense-range extension constructor and SchwartzMap.toLp_fourier_eq.
