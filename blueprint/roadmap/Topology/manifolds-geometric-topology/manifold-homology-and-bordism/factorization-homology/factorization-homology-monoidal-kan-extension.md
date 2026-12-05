# Factorization homology is monoidal left Kan extension

For a presentably symmetric monoidal target V whose tensor preserves small colimits
separately, factorization homology defines a symmetric monoidal left Kan extension from
Disk_n^B to Mfld_n^B and is left adjoint to restriction along the disk inclusion.

## Proof sketch

Presentability supplies the small disk-over-manifold colimits. The pointwise
Kan-extension theorem gives the underlying functor, and tensor-colimit compatibility
identifies its value on disjoint unions with tensor products. The Kan-extension
adjunction then restricts to symmetric monoidal functors.

## Depends on

- [Factorization homology](factorization-homology.md)
- [Presentably symmetric monoidal infinity-category](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/presentably-symmetric-monoidal-infinity-category.md)

## Sources

- David Ayala and John Francis, Factorization homology of topological manifolds, Journal of Topology 8(4) (2015), 1045–1084, DOI 10.1112/jtopol/jtv 028 — [checked edition](https://arxiv.org/pdf/1206.5522v6), Proposition 3.7, complete proof.
