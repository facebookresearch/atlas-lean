# Recursive hom objects and parallel cells

For an $(n+1)$-fold Segal space $C$ in Kan complexes, $n\ge 0$, fix two vertices $x,y$ of its all-zero space. The hom object from $x$ to $y$ is the homotopy fibre of the first source–target map $(d_1,d_0)$ over $(x,y)$, with the endpoints extended by degeneracies in the remaining $n$ directions.

## Idea

Fixing the endpoints lowers the height by one. Iterating this operation keeps the boundary of each cell. Passing to components is a separate step: in a two-fold space it gives the arrows, not the objects, of a hom category. For hom objects in an enriched functor category instead, see [Enriched categories and full functor mapping objects](../../../../enriched-categories/development-route/enriched-functor-mapping.md).

## Statements

- [The hom object as an endpoint fibre](endpoint-hom-fibre.md)
- [Completeness of lower-height hom objects](hom-completeness.md)
- [Parallel cells with a fixed boundary](parallel-cell-boundaries.md)
- [Identities and composition in a Segal direction](segal-cell-composition.md)
- [Transport of hom objects along endpoint paths](hom-endpoint-transport.md)
- [Precomposition and postcomposition on Segal mapping spaces](mapping-space-whiskering.md)
- [The hom category at height two](two-fold-hom-category.md)

## Sources

Two related constructions use different hypotheses:

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=28), *Algebraic & Geometric Topology* 19 (2019), Remark 2.18 and Lemma 2.22 (pp. 560–562), discuss hybrid hom objects and the comparison of iterated looping with completion under the lemma's $k$-hybrid hypothesis. This is separate from completeness of the hom of a complete space.
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/pdf/1308.3574v1#page=20), lecture notes, arXiv:1308.3574v1 (2013), Definitions 7.1 and 7.3 (pp. 20–21), describes homotopy and level bicategories for Segal $n$-categories with discrete objects. These are not point-set identifications with complete Segal models.
