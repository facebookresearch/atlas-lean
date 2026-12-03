# The spectral module right-Kan recipe sends prestack colimits to limits

Fix U⊂V⊂W and the V-small affine spectral test category in spectral-prestack. For a V-small diagram of those prestacks, the full right-Kan module recipe satisfies D_qc(colim_i X_i)≃lim_i D_qc(X_i), with limits in Cat_W. In particular, its value on a represented affine is the full Mod_R. The comparison retains derived extension-of-scalars diagrams on all morphisms.

## Proof sketch

The prestack category is the free V-cocompletion of the affine test category. Regard the affine module functor as a covariant functor into Cat_W^op, which has the necessary V-small colimits. Its colimit extension is characterized by the full presheaf universal property. Taking opposites identifies its value with the full limit over affine maps into the prestack, precisely the prescribed right-Kan formula; the universal property then gives the displayed colimit-to-limit comparison.

## Depends on

- [Spectral prestack on connective commutative ring spectra](spectral-prestack.md)
- [Full affine diagram of spectral module categories](spectral-affine-module-diagram.md)
- [Quasi-coherent infinity-category of a spectral prestack](spectral-quasi-coherent-infinity-category.md)

## Proof depends on

- [Presheaves are the free small-colimit completion](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [Representables generate presheaves under small colimits](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [Pointwise left Kan extension](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Sources

- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.3 — [source edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/QCoh.pdf), §1.1.3–§1.1.4, right-Kan-extension formula; the categorical recipe is model-independent.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem5.1.5.6 and the Yoneda-density/left-Kan formula.
