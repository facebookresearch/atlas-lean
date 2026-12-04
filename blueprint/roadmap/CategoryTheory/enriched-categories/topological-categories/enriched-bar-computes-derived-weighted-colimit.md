# The enriched bar computes the derived weighted colimit

Under the supplied enriched-bar model and deformation hypotheses, the total left derived weighted colimit is

$$
\mathbb L(G\otimes_{\mathcal C}F)\cong B(QG,\mathcal C,QF).
$$

Here $QG$ and $QF$ are the specified pointwise-cofibrant enriched replacements. If the original weight and diagram are already pointwise cofibrant, their un-replaced bar has the same homotopy type. The replacement cannot be omitted merely because the diagram takes values in topological spaces.

## Proof sketch

The regular bar resolves a diagram by its extra-degeneracy contraction. Co-Yoneda and interchange of coends identify the weighted colimit of that resolution with the two-sided bar. Homotopy invariance on cofibrant inputs makes this resolution a left deformation for the weighted-colimit bifunctor. The universal property of a total left derived functor gives the displayed comparison.

## Depends on

- [Enriched diagram replacement](../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/enriched-diagram-left-deformation.md)
- [Reedy realization input](../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/reedy-cofibrant-simplicial-input.md)
- [Enriched bar in tensored category](enriched-bar-in-tensored-category.md)
- [Enriched bar cofibrancy hypotheses](enriched-bar-cofibrancy-hypotheses.md)

## Proof depends on

- [Enriched bar preserves cofibrant weak equivalences](enriched-bar-preserves-cofibrant-weak-equivalences.md)

## Expansion

Represent the regular enriched bar augmentation and extra-degeneracy contraction, the co-Yoneda/coend interchange formula, and the precise left-deformation/derived-functor criterion used here. Applying this statement to the Rezk/EKMM diagram additionally requires the actual indexing-category cofibrancy, well-pointedness and enriched replacement hypotheses; do not clear them from generic enrichment alone.

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked source](https://emilyriehl.github.io/files/cathtpy.pdf), Theorem 9.2.6 and Corollary 9.2.7, p. 114; Remark 9.2.8 and Warning 9.2.9, pp. 114–115.
