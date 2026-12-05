# Full spectral quasi-coherent categories satisfy fpqc Cech descent

Let X be a spectral fpqc stack and U→X a faithfully flat qcqs cover with Cech nerve U_bullet. In the larger ambient category of full infinity-categories, restriction gives D_qc(X)≃lim_[n]∈Δ D_qc(U_n). The equivalence is symmetric monoidal and includes every coherent module morphism. If the cover and its affine refinements are U-small, the diagram uses only U-small colimits and the prescribed U-sized module categories.

## Proof sketch

The affine module functor sends the Cech nerve of every affine faithful-flat cover to a limit, by full module descent. Its right-Kan extension sends prestack colimits to limits. Thus it inverts the maps generating fpqc sheafification: this follows from the universal localization property by testing mapping spaces into its values. In the fpqc sheaf category the cover is an effective epimorphism and X is the realization of its Cech nerve. Apply the colimit-to-limit extension to that realization. Tensor products and all algebra/module action maps commute with the compatible affine restrictions, so the comparison is symmetric monoidal.

## Depends on

- [Quasi-coherent infinity-category of a spectral prestack](spectral-quasi-coherent-infinity-category.md)
- [Faithful flatness of connective commutative ring spectra](faithfully-flat-spectral-algebra.md)
- [Cech nerve of a morphism](../../../../CategoryTheory/topos-theory/infinity-toposes/presentations-and-descent/cech-nerve.md)

## Proof depends on

- [Faithfully flat descent of full spectral module categories](faithfully-flat-spectral-module-descent.md)
- [The spectral module right-Kan recipe sends prestack colimits to limits](spectral-qcoh-sends-prestack-colimits-to-limits.md)
- [Sheafification on a small infinity-site](../../../../CategoryTheory/topos-theory/infinity-toposes/presentations-and-descent/infinity-sheafification.md)
- [Effective epimorphism of an infinity-topos](../../../../CategoryTheory/topos-theory/infinity-toposes/presentations-and-descent/effective-epimorphism.md)

## Sources

- Akhil Mathew, The Galois group of a stable homotopy theory, Advances in Mathematics 291 (2016), 403–541, DOI 10.1016/j.aim.2015.12.017 — [source edition](https://arxiv.org/pdf/1404.2156v2), Theorem 3.1, affine full-module descent.
- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Proposition 3.4, explicitly D(X)≃Tot(D(U_bullet)) and D(S)≃Tot(D(V_bullet)) in the spectral convention.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), §6.2.3, effective epimorphisms and Cech nerves.
