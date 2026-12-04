# A compact spectral unit reconstructs its module category

Let C be a presentable stable symmetric-monoidal category with compatible
colimit-preserving spectral tensoring. If its tensor unit is compact and generates C,
then Map_C(1,−) gives a symmetric-monoidal equivalence C≃Mod(End_C(1)).

## Proof sketch

The canonical spectral action has right adjoint Map_C(1,−). Compactness plus stability
makes that right adjoint preserve coproducts and all colimits; generation makes it
conservative. Its projection formula is an equivalence on sphere shifts and hence on all
spectra by colimits. Apply the published monadic projection-formula reconstruction. This
argument does not use an HA-only theorem as the sole settlement.

## Depends on

- [The mapping spectrum of a stable ∞-category](../../../../higher-categories/stable-infinity-categories/mapping-spectrum.md)
- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)

## Proof depends on

- [Projection-formula reconstruction as modules](../monoidal-categories-and-algebras/projection-formula-monadic-reconstruction.md)

## Sources

- A. Mathew, N. Naumann and J. Noel, Nilpotence and descent in equivariant stable homotopy theory, Advances in Mathematics 305 (2017), 994–1084 — [checked edition](https://arxiv.org/pdf/1507.06869v2), Construction 5.23, Definition 5.27 and Proposition 5.29, checked in the original source text.
- A. Mathew and L. Meier, Affineness and chromatic homotopy theory, Journal of Topology 8 (2015), 476–528 — [checked edition](https://arxiv.org/abs/1311.0514), Theorems 3.3/3.5 and Corollary 3.7 are the application; settlement for the exact symmetric-monoidal claim is the independent MNN proof above.
