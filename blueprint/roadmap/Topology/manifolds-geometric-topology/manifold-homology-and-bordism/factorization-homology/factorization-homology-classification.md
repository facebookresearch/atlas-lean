# Disk algebras classify manifold homology theories

For a presentably symmetric monoidal target V with separately colimit-preserving tensor
product, factorization homology gives an equivalence from Disk_n^B-algebras to V-valued
homology theories of B-framed n-manifolds in the finite-good-cover domain. Its inverse
is restriction to disks.

## Proof sketch

The disk inclusion is fully faithful, giving an equivalence unit. The source proves the
counit on thickened spheres by collar excision, then by topological handle
decompositions for dimensions other than four. In dimension four it removes a point to
obtain a smoothable complement, applies the smooth handle argument there, and uses
collar-gluing with a disk to recover the original manifold.

## Depends on

- [Disk algebra](disk-algebra.md)
- [Manifold homology theory](manifold-homology-theory.md)
- [Presentably symmetric monoidal infinity-category](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/presentably-symmetric-monoidal-infinity-category.md)

## Proof depends on

- [Factorization homology is monoidal left Kan extension](factorization-homology-monoidal-kan-extension.md)
- [Collar-gluing excision for factorization homology](factorization-homology-excision.md)

## Expansion

- Topological handle decomposition (including dimensions 3/5 distinctions) and punctured smoothability in dimension 4 retain canonical geometric support pages; do not claim all topological4-manifolds have handles.

## Sources

- David Ayala and John Francis, Factorization homology of topological manifolds, Journal of Topology 8(4) (2015), 1045–1084, DOI 10.1112/jtopol/jtv 028 — [checked edition](https://arxiv.org/pdf/1206.5522v6), Theorem 3.24, complete proof.
