# The cubical Yoneda embedding

For a tricategory $S$ and a Gray-category $G$, form the Gray-category $[S,G]$ of trihomomorphisms, tritransformations, trimodifications and perturbations. For a cubical tricategory $T$ construct the Yoneda embedding

$$
T\longrightarrow [T^{\mathrm{op}},\mathrm{Gray}],\qquad x\longmapsto T(-,x),
$$

where $\mathrm{Gray}$ is the Gray-category of strict two-categories, strict two-functors, pseudonatural transformations and modifications. The induced maps of hom two-categories are biequivalences. The cubical hypothesis concerns the source of this embedding, not the source $S$ of the general functor construction.

## Depends on

- [Algebraic tricategories](algebraic-tricategories.md)
- [Trihomomorphisms with weak unit comparisons](trihomomorphisms.md)
- [Tritransformations, trimodifications and perturbations](higher-cells.md)
- [Gray-categories and their underlying tricategories](gray-categories.md)
- [Cubical tricategory](cubical-tricategory.md)
- [Biequivalence and bicategory strictification](../biequivalence-strictification.md)

## Proof depends on

- [Identities and composition of trihomomorphisms](composition.md)

## Expansion

1. Construct cubical composition of transformations into a Gray target and the remaining Gray operations on the functor object.
2. Construct the opposite and the Yoneda map through dimension three. For each hom comparison prove local equivalence and essential surjectivity up to equivalence.
3. For the object-bijective version, tag represented objects by their sources and retain the full hom two-categories on transformations equivalent to represented ones. Check closure under every operation before corestricting.

## References

- Nick Gurski, [*Coherence in Three-Dimensional Category Theory*](https://assets.cambridge.org/97811070/34891/excerpt/9781107034891_excerpt.pdf), Cambridge University Press, 2013, Introduction, pp. 8–9.
- Nick Gurski, [*Biequivalences in tricategories*](https://tac.mta.ca/tac/volumes/26/14/26-14.pdf), *Theory and Applications of Categories* 26 (2012), 349–384, §4, p. 367 and the proof of Theorem 4.5, p. 372.
- Stephen Lack, [*Bicat is not triequivalent to Gray*](https://tac.mta.ca/tac/volumes/18/1/18-01.pdf), *Theory and Applications of Categories* 18 (2007), 1–3, §1, p. 1, for the self-enrichment.
