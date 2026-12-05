# The relative cotangent of an idempotent spectral algebra vanishes

Let $R$ be a connective commutative ring spectrum and let $A$ be a commutative $R$-algebra. If the multiplication $\mu:A\otimes_R A\to A$ is an equivalence (equivalently, either canonical coprojection $A\to A\otimes_R A$ is an equivalence), then the relative cotangent complex $L_{A/R}$ is zero in $\operatorname{Mod}_A$.

## Proof sketch

Base change identifies $L_{A⊗_R A/A}$, where the first A is the base, with $(A⊗_R A)⊗_A L_{A/R}$ using the second factor. The multiplication equivalence identifies that relative cotangent with $L_{A/A}=0$, and identifies the base-changed module with $L_{A/R}$. Hence it vanishes. The zero cotangent of the identity follows from its contractible derivation space.

## Depends on

- [Compact localization of a commutative algebra object](compact-localization-of-commutative-algebra.md)
- [The relative cotangent complex of commutative ring spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/relative-cotangent-complex.md)

## Proof depends on

- [Base change for spectral cotangent complexes](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/cotangent-base-change.md)
- [The cotangent complex represents derived derivations](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/cotangent-represents-derivations.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Lemma 2.5, applied to the affine spectral stack $\operatorname{Spec}(R)$.
