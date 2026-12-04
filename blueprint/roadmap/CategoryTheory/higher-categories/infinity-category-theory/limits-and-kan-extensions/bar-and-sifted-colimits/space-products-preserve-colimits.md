# Products with a space preserve colimits

For a space X, the functor X×− on spaces preserves small colimits. The product uses the infinity-category of spaces and its homotopy-invariant colimits.

## Proof sketch

Use Kan complexes to present spaces. For a Kan target Z, the native simplicial internal hom Z^X is Kan, and the exponential adjunction gives Z^(X×Y)≃(Z^X)^Y. The coherent-nerve mapping comparison identifies these function complexes with the mapping spaces of the space infinity-category. Thus Map(X×Y,Z)≃Map(Y,Z^X), naturally in Y,Z, so X×− is left adjoint to the function-space functor and preserves every small colimit.

## Depends on

- [Colimit in an infinity-category](../infinity-colimit.md)

## Proof depends on

- [Function complexes with Kan target are Kan](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/kan-function-complex.md)
- [Coherent nerve preserves derived mapping spaces](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/coherent-nerve-mapping-comparison.md)
- [Right adjoints of infinity-categories preserve limits](../infinity-right-adjoints-preserve-limits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 6.1.3.14(1) and Remark 5.5.8.12, independent published product-colimit statement; the explicit function-complex proof uses Theorem 2.2.0.1, the Kan-complex presentation of spaces and the dual of Proposition 5.2.3.5.
