# A base-change-compatible noncommutative unit gives a normed spectrum

For the scheme-level norm-compatible comparison L:SH^⊗→SH_nc^⊗, let u_nc be its relative right adjoint and let 1_nc be the noncommutative unit section. Suppose that for every scheme map f:T→S the canonical comparison f^*u_nc,S(1_nc,S)→u_nc,T(1_nc,T) is an equivalence. Then the composite u_nc(1_nc) is a section over finite étale scheme spans, cocartesian over Sch^op, and hence defines coherent normed motivic spectra E_S=u_nc,S(1_nc,S) over the admissible qcqs bases.

## Proof sketch

Apply the relative right-adjoint criterion to the comparison of cocartesian fibrations, using the colimit-preserving fiberwise left adjoints. Compose the resulting relative right adjoint with the unit section to obtain a section of SH^⊗. The assumed canonical base-change equivalences make this section cocartesian on backward maps. Definition 7.1 therefore supplies the coherent finite étale norm maps, including composition, base change and fold multiplication. In the source KGL application the separate unit identification and the absolute KGL base-change theorem verify the displayed assumption.

## Depends on

- [The stable norm comparison extends from affines to schemes](scheme-norm-compatible-noncommutative-comparison.md)
- [Normed motivic spectra](../normed-motivic-spectrum.md)

## Proof depends on

- [Relative right adjoints for locally cocartesian fibrations](../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/locally-cocartesian-relative-right-adjoint.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Theorem 15.22 proof, p. 90, relative right adjoint and composition with the unit section; Definition 7.1. The displayed base-change hypothesis isolates the condition supplied by the source unit/KGL identification.
