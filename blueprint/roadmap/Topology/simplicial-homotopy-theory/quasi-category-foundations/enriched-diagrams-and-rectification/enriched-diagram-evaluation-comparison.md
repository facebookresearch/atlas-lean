# Enriched evaluation presents the derived diagram mapping object

Let A be a combinatorial simplicial model category, C a small simplicial category, and U
a C-chunk. For every small simplicial category D, evaluation (U^C)° ⊗ C → U° induces a
natural bijection Hom_{hCat_Δ}(D,(U^C)°) ≅ Hom_{hCat_Δ}(C⊗D,U°).

## Proof sketch

The source first proves the corresponding comparison for the entire enriched model
category, then applies the fully faithful chunk comparison to retain precisely the
chosen U-valued diagrams. Composition with evaluation is the displayed bijection.

## Depends on

- [A chunk compatible with a simplicial index](simplicial-index-chunk.md)
- [Homotopy-coherent nerve](../coherent-nerve-and-enrichment/homotopy-coherent-nerve.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary A.3.4.14, complete proof through Proposition A.3.4.13 and Corollary A.3.4.11.
