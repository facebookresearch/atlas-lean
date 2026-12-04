# Enriched bars preserve weak equivalences on cofibrant inputs

Under the supplied enriched-bar cofibrancy hypotheses, $B(G,\mathcal C,F)$ preserves weak equivalences between pointwise cofibrant weights $G$ and pointwise cofibrant enriched diagrams $F$. The regular bar resolutions $B(\mathcal C,\mathcal C,F)$ and $B(G,\mathcal C,\mathcal C)$ remain pointwise cofibrant.

## Proof sketch

The unit cofibrations and cofibrant hom-objects make each simplicial bar latching map a cofibration. The enriched tensor axioms imply that an input weak equivalence induces a levelwise weak equivalence. Realization is left Quillen for the Reedy model structure, so it preserves this equivalence between Reedy-cofibrant simplicial objects and preserves cofibrancy. The same argument, with a representable weight or diagram, gives the regular bar assertions.

## Depends on

- [Reedy realization input](../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/reedy-cofibrant-simplicial-input.md)
- [Enriched bar in tensored category](enriched-bar-in-tensored-category.md)
- [Enriched bar cofibrancy hypotheses](enriched-bar-cofibrancy-hypotheses.md)

## Expansion

Represent the actual Reedy latching/cofibration and realization-left-Quillen inputs used by the cited proof, or reuse their exact current canonical statements. This theorem is source-supported, but its proof prerequisites are not replaced by names in a hypothesis bundle.

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked source](https://emilyriehl.github.io/files/cathtpy.pdf), Lemma 9.2.4 and proof sketch, pp. 112–113; Theorem 5.2.3, p. 58.
