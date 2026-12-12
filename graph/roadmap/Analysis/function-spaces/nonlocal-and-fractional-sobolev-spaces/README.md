# Nonlocal and fractional Sobolev spaces

Function spaces governed by nonlocal kernels with horizon $\delta > 0$ and singular fractional kernels of order $s \in (0, 1)$, covering nonlocal Poincaré–Friedrichs bounds, fractional Sobolev embeddings, fractional Laplacian representations, and local limits as $\delta \to 0^+$, $s \to 1^-$, and $s \to 0^+$.

For $p = 2$ on $\mathbb{R}^d$, the Fourier-defined fractional Sobolev space $H^s(\mathbb{R}^d)$ coincides with the Bessel potential space ([`BesselPotentialSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/FunctionalSpaces/BesselPotentialSpace.lean#L47 "BesselPotentialSpace") and [`besselPotential`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Sobolev.lean#L72 "besselPotential") in Mathlib), built on Bochner integration ([`integral_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L187 "integral_eq")) and the $L^2$ Fourier isometry ([`fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L49 "fourierTransformₗᵢ")).

- [Nonlocal energy space and volume-constrained subspace](nonlocal-energy-space-and-volume-constraints.md)
- [Nonlocal Poincaré–Friedrichs inequality](nonlocal-poincare-friedrichs-inequality.md)
- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Fractional Sobolev embeddings and Rellich–Kondrachov compactness](fractional-sobolev-embedding-and-compactness.md)
- [Equivalence of integral and Fourier fractional Laplacians](fractional-laplacian-integral-and-fourier-equivalence.md)
- [Caffarelli–Silvestre extension for the fractional Laplacian](caffarelli-silvestre-extension-for-fractional-laplacian.md)
- [Bourgain–Brezis–Mironescu local limit theorem](bourgain-brezis-mironescu-limit-theorem.md)
- [Maz'ya–Shaposhnikova zero-order fractional limit](mazya-shaposhnikova-zero-order-fractional-limit.md)

## Related topics

- [Sobolev embedding theorem](../sobolev-embedding-theorem/README.md)
- [Rellich–Kondrachov theorem](../rellich-kondrachov-theorem/README.md)
- [Nonlocal vector calculus and peridynamics](../../partial-differential-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/README.md)
