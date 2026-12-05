# Sifted colimits of commutative algebra objects are created

Let C be a U-presentable symmetric monoidal infinity-category whose tensor preserves U-small colimits separately. For a U-small sifted index K, CAlg(C) admits K-colimits and U:CAlg(C)→C creates them. In particular it creates filtered colimits and geometric realizations.

## Proof sketch

For every finite n, the sifted diagonal K→K^n is cofinal, so $(colim_K A_i)^{⊗n}≃colim_K A_i^{⊗n}$. The operations indexed by finite pointed sets therefore pass to the underlying colimit, and the same pointwise colimit construction passes their coherent identities. Since K is nonempty and sifted, the unit is preserved as well. Testing maps into any algebra turns the underlying colimit into the limit of the full operation-compatible mapping spaces, giving creation of the algebra colimit.

## Depends on

- [Commutative algebras in a symmetric monoidal infinity-category](commutative-algebra-infinity-category.md)
- [Presentably symmetric monoidal infinity-category](../../derived-morita-theory/monoidal-categories-and-algebras/presentably-symmetric-monoidal-infinity-category.md)
- [Sifted infinity-category](../../../../higher-categories/infinity-category-theory/sifted-colimits/sifted-infinity-index.md)

## Proof depends on

- [Filtered and geometric-realization indices are sifted](../../../../higher-categories/infinity-category-theory/sifted-colimits/filtered-and-geometric-indices-are-sifted.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.1 — [source edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §3.3.1, full finite-pointed-set algebra data.
- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Theorem 4.1, filtered algebra colimits used by the forgetful right adjoint.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.8.10, finite products and sifted colimits.
- Jacob Lurie, Higher Algebra, author manuscript of 18 September 2017 — [source edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Proposition 3.2.3.1, comparison supplement.
